"""
sudoku_solver.py

Implement the function `solve_sudoku(grid: List[List[int]]) -> List[List[int]]` using a SAT solver from PySAT.
"""
import pysat
from pysat.formula import CNF
from pysat.solvers import Solver
from typing import List

def solve_sudoku(grid: List[List[int]]) -> List[List[int]]:
    """Solves a Sudoku puzzle using a SAT solver. Input is a 2D grid with 0s for blanks."""

    cnf = CNF()

    # Helper to generate a unique code(integer) from (i, j, number) (base 9 representation)
    def get(i, j, n):
        return (i - 1) * 81 + (j - 1) * 9 + n
   
                
    # Every cell must have at least one number
    for i in range(1, 10):
        for j in range(1, 10):
            cnf.append([get(i, j, n) for n in range(1, 10)])


    

    for i in range(1, 10):
        for num in range(1, 10):
            # For each row i, number n can appear at most once.
            for j1 in range(1, 10):
                for j2 in range(j1 + 1, 10):
                    cnf.append([-get(i, j1, num), -get(i, j2, num)])

            # For each column i, number n can appear at most once.
            for i1 in range(1, 10):
                for i2 in range(i1 + 1, 10):
                    cnf.append([-get(i1, i, num), -get(i2, i, num)])

    # Each number must be present in each 3x3 subgrid exactly once
    for r in range(1, 10, 3):
        for c in range(1, 10, 3):
            for num in range(1, 10):
                vals = [ get(r + p, c + q, num) for p in range(3) for q in range(3) ]
                for i in range(9):
                    for j in range(i + 1, 9):
                        cnf.append([-vals[i], -vals[j]])


    # Any cell can't have two different numbers
    for i in range(1, 10):
        for j in range(1, 10):
            for n1 in range(1, 10):
                for n2 in range(n1 + 1, 10):
                    cnf.append([-get(i, j, n1), -get(i, j, n2)])
    
    
    
     #The non-zero initial grid values must remain the same
    for i in range(1,10):
        for j in range(1, 10):
            if not grid[i-1][j-1] :continue
            cnf.append([get(i, j, grid[i-1][j-1])])                

    with Solver(name='glucose3') as solver:
        solver.append_formula(cnf.clauses)
        if not solver.solve():
            return grid # Should not happen for a valid Sudoku 
        
        model = solver.get_model()

    res = [[0] * 9 for _ in range(9)]
    for num in model:
        if num > 0:
            val = num - 1
            # Decode the value back to (row, column, number)
            r = val // 81
            c = (val % 81) // 9
            n = (val % 9) + 1
            res[r][c] = n
            
    return res