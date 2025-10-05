from pysat.formula import CNF,IDPool
from pysat.solvers import Solver 

def read_input():

    num_clauses=int(input().strip()) #first line of input
    formula=[]

    for _ in range(num_clauses):
        row=input().strip() #clause string

        if row == "":
            formula.append([]) #empty clause allowance to not crash later
            continue

        clause=list(map(int,row.split())) #clause list
        formula.append(clause)

    return formula 



def check_cnf(formula, row): #row is the assign_bits list we are going to use, basically a row of truth table of input vars
    if not formula or (len(formula)==1 and not formula[0]): #trivial sat
        return 1
    
    """Check whether given CNF formula is SAT"""
    for clause in formula:
        sat=False
        for literal in clause:
            idx=abs(literal)-1
            val=row[idx] #value assigned
            if (literal > 0 and val==1) or (literal < 0 and val==0): #if any literal evaluates to true, clause is SAT
                sat=True
                break
        if not sat:
            return 0
    return 1

def build_circuit(formula, n_gates, vpool):  
    cnf=CNF()   #making the cnf object for SAT solver

    """Calculating number of distinct variables in given CNF formula"""
    n_primary_vars=0
    for clause in formula:
        for literal in clause:
            if abs(literal)>n_primary_vars:
                n_primary_vars=abs(literal)

    """Helper functions that encode a unique integer for every tuple we give it"""
    def select_var(gate, source):
        #making variables that determine whether a source is the input to a gate      
        return vpool.id(('sel',gate,source))
    
    def gate_output_var(gate, pattern):
        #variable indicates the state of the output, given a truth table row of input. 
        return vpool.id(('out',gate,pattern))
    
    def input_primary_var(idx, pattern):
        #represents primary input index for given row (basically row[idx])
        return vpool.id(('x',idx,pattern))
    
    def helper_var(gate, pattern, source_idx):
        #intermediate needed for NAND gate encoding 
        return vpool.id(('h', gate, pattern, source_idx))

    select_decode_list=[]  #useful for decoding the input and gate variables later

    """Wiring Constraints"""
    for gate in range(1, n_gates+1):

        """this represents the number of variables that can be called the inputs to a NAND gate.
           NAND gates are ordered here so as to prevent cycles forming, as we dont want latches to form
           in our combinational circuit. """
        possible_sources= list(range(1, n_primary_vars+1)) + [-k for k in range(1, gate)] #Here, to not have confusion, we seperate output variables from primary inputs by giving them negative index

        #atleast 1 input must be selected from the sources for every gate
        atleast_one_clause= [select_var(gate, source) for source in possible_sources]
        cnf.append(atleast_one_clause)

        #keeping track for decoding, filling select_decode_list
        for source in possible_sources:
            select_value= select_var(gate, source)
            select_decode_list.append((select_value,('sel',gate,source)))

    """Truth Table matching, for each row - we try to make final output equivalent to CNF formula output"""
    total_patterns= 1<<n_primary_vars if n_primary_vars>0 else 1
    for pattern in range(total_patterns):

        #mapping of input variable ids and indexes
        primary_inputs= {i: input_primary_var(i, pattern) for i in range(1, n_primary_vars+1)}

        assign_bits=[] #making the bit vector for all truth values

        """Truth table row formation"""
        for i in range(1,n_primary_vars+1):
            truth_val= (pattern >>(i-1))&1 #moves the ith bit to the rightmost position, then using and with 1, isolates it.
            assign_bits.append(truth_val) #truth value of ith primary input
            cnf.append([primary_inputs[i]] if truth_val==1 else [-primary_inputs[i]]) #forces the solver to assign correct truth value to the ith variable

        """NAND gate semantics"""
        gate_output_vars={}
        for g in range(1,n_gates+1):

            g_output= gate_output_var(g, pattern) #creating output variable for the gth gate
            gate_output_vars[g]= g_output #mapping the index with variable created 

            """Intermediate variable"""
            A_g_p = vpool.id(('A',g,pattern)) #denotes the AND of all sources selected as inputs

            possible_sources = list(range(1, n_primary_vars+1)) + [-k for k in range(1, g)]

            # We define A_g_p by specifying when it must be FALSE.
            # A_g_p is FALSE if AT LEAST ONE selected input is FALSE.
            
            """NAND gates can be thought of as gates that output the OR of COMPLEMENTS of inputs
               So, the output will be true if any input's complement is 1, that is the input is FALSE.
               The source then must be an input and be false to make the output true, hence the helper variable"""
            helpers=[]
            for source_idx in possible_sources:
                helper= helper_var(g,pattern,source_idx) # We create a helper variable for each source that is TRUE if that source is selected AND its value is FALSE for this pattern.
                helpers.append(helper)

                #whether the source is an input or not
                source_switch= select_var(g, source_idx)

                #id of the source at source_idx
                source_val= primary_inputs[source_idx] if source_idx>0 else gate_output_vars[-source_idx]

                # Encoding the logic: helper <=> (source_switch AND NOT source_val)
                # The next three clauses work together to enforce this equivalence. This is a Tseitin encoding for an AND gate.

                # Clause 1: helper => source_switch  (Converts to: ¬helper ∨ source_switch)
                # If the failure condition is met, it must be that the switch was ON.
                cnf.append([-helper, source_switch])

                # Clause 2: helper => NOT source_val (Converts to: ¬helper ∨ ¬source_val)
                # If the failure condition is met, it must be that the signal's value was FALSE.
                cnf.append([-helper, -source_val])

                # Clause 3: (source_switch AND NOT source_val) => helper (Converts to: ¬source_switch ∨ source_val ∨ helper)
                # If the switch is ON and the signal's value is FALSE, then the failure condition must be met.
                cnf.append([-source_switch, source_val, helper])

            # Clause Set 1: (h1 OR h2 OR ...) => NOT A_g_p
            # This is equivalent to (hi => NOT A_g_p) for all i. (Converts to: ¬hi ∨ ¬A_g_p)
            # If ANY of the failure conditions are met, then the aggregated AND (A_g_p) must be FALSE.
            for h in helpers:
                cnf.append([-A_g_p, -h])
            
            # Clause Set 2: NOT A_g_p => (h1 OR h2 OR ...)
            # (Converts to: A_g_p ∨ h1 ∨ h2 ∨ ...)
            # If the aggregated AND (A_g_p) is FALSE, it must be that AT LEAST ONE of the failure conditions was met.
            cnf.append([A_g_p] + helpers)

            # ##The Final Inversion for the NAND Gate ###
            # We have now perfectly defined A_g_p as the AND of all selected inputs.
            # The final output of the NAND gate is simply the negation of A_g_p.

            # g_output <=> NOT A_g_p 
            # This is the Tseitin encoding for a NOT gate.

            # Clause 1: g_output => NOT A_g_p (Converts to: ¬g_output ∨ ¬A_g_p)
            # If the gate's output is TRUE, then the aggregated AND must have been FALSE.
            cnf.append([-g_output, -A_g_p])

            # Clause 2: NOT A_g_p => g_output (Converts to: A_g_p ∨ g_output)
            # If the aggregated AND was FALSE, then the gate's output must be TRUE.
            cnf.append([g_output, A_g_p])

        if n_gates>0: #n_gates=0 handled seperately 
            pattern_ans = check_cnf(formula, assign_bits) #formula truth value
            final_out_pattern= gate_output_var(n_gates, pattern) #final output creation
            cnf.append([final_out_pattern] if pattern_ans==1 else [-final_out_pattern]) #one to one corresponddence of pattern_ans and final_out_pattern

    return cnf, select_decode_list

"""We find the minimum number of gates through brute force, checking by incrementing number of gates till sat solver gives SAT for the first time """
def minimum_synthesizer(formula, max_gates=12):

    for n_gates in range(1,max_gates+1):
        vpool=IDPool() #fresh variables to avoid conflicts
        cnf, decode = build_circuit(formula, n_gates, vpool) #formula, select_decode_list

        with Solver(name='Glucose3', bootstrap_with=cnf.clauses) as S: #bootstrap_with to directly give the formula to sat solver without creating empty instance
            sat= S.solve()
            if not sat:
                continue #check till it gives SAT

            model= set(S.get_model()) #satisfying assignment - minimal nand gate circuit

            # Now we decode the raw model into a human-understandable wiring diagram.

            # First, create a dictionary to hold the list of inputs for each gate.
            wiring= {i:[] for i in range(1,n_gates+1)} 

            for var_id,(tag, gate_num, source_var) in decode: # variable IDs back to their meaningful names like ('sel', gate, source).
                
                # We check if the selector variable's ID is in the solver's model.
                # If it is, it means the solver set this "switch" to ON.
                if var_id in model:
                    # If the switch is ON, we add its source to the wiring diagram for that gate.
                    wiring[gate_num].append(source_var) 

            return n_gates, wiring
            
    return None, None #backup, in case limit exceeds

def print_circuit(wiring): 

    num_gates=max(wiring.keys()) #final gate will be the number with highest key

    for gate in range(1,num_gates+1):
        #we need unique inputs when a gate takes some distinct inputs (as copies will be redundant)
        distinct_inputs=sorted(list(set(wiring[gate])))

        #special case when only 1 input is taken, that will not make sense so we show a copy of it
        if len(distinct_inputs)==1:
            distinct_inputs.append(distinct_inputs[0])
        
        inputs=[] #final formatted string 

        for input in distinct_inputs:
            inputs.append(f"{'x' if input>0 else 'G'}{abs(input)}")
        
        inputs.sort() #for clean values within a nand gate

        print(f"G{gate} = NAND({', '.join(inputs)})")
        
    print(f"OUTPUT = G{num_gates}")



if __name__ == "__main__":

    formula=read_input() #formula

    #only 1 literal, ([1] case), p in which case, we dont need NAND gates
    if len(formula)==1 and len(formula[0])==1 and formula[0][0]>0:
        var_num=formula[0][0]
        print(f"OUTPUT = G{var_num}")
        print("Total NAND gates used: 0")

    #non trivial CNFs
    else:
        gates, wiring = minimum_synthesizer(formula, max_gates=12)

        #if limit exceeds
        if gates is None:
            print("No Solution")

        else:
            print_circuit(wiring)
            print(f"Total NAND gates used: {gates}")
