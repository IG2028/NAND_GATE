"""
Sokoban Solver using SAT (Boilerplate)
--------------------------------------
Instructions:
- Implement encoding of Sokoban into CNF.
- Use PySAT to solve the CNF and extract moves.
- Ensure constraints for player movement, box pushes, and goal conditions.

Grid Encoding:
- 'P' = Player
- 'B' = Box
- 'G' = Goal
- '#' = Wall
- '.' = Empty space
"""

from pysat.formula import CNF
from pysat.solvers import Solver

# Directions for movement
DIRS = {'U': (-1, 0), 'D': (1, 0), 'L': (0, -1), 'R': (0, 1)}


class SokobanEncoder:
    def __init__(self, grid, T):
        """
        Initialize encoder with grid and time limit.

        Args:
            grid (list[list[str]]): Sokoban grid.
            T (int): Max number of steps allowed.
        """
        self.grid = grid
        self.T = T
        self.N = len(grid)
        self.M = len(grid[0])

        self.goals = []
        self.boxes = []
        self.player_start = None

        # TODO: Parse grid to fill self.goals, self.boxes, self.player_start
        self._parse_grid()

        self.num_boxes = len(self.boxes)
        self.cnf = CNF()

    def _parse_grid(self):
        """Parse grid to find player, boxes, and goals."""
        # TODO: Implement parsing logic
        b=1
        g=1
        for i in range(self.N):
            for j in range(self.M):
                if self.grid[i][j] == 'G':
                    self.goals.append((i,j))
                    g += 1
                elif self.grid[i][j] == 'B':
                    self.boxes.append((b, i, j))
                    b += 1
                elif self.grid[i][j] == 'P':
                    self.player_start = (i, j)
        

    # ---------------- Variable Encoding ----------------
    def var_player(self, x, y, t):
        """
        Variable ID for player at (x, y) at time t.
        """
        return t*self.N*self.M + x*self.M + y+1

    def var_box(self, box, x, y, t):
        """
        Variable ID for box b at (x, y) at time t.
        """
        b, _, _ = box
        offset = (self.T + 1) * self.N * self.M
        val = ((b - 1) * (self.T + 1) * self.N * self.M) + \
                             (t * self.N * self.M) + \
                             (x * self.M) + y
        return 1 + offset + val


    # ---------------- Encoding Logic ----------------
    def encode(self):
        """
        Build CNF constraints for Sokoban:
        - Initial state
        - Valid moves (player + box pushes)
        - Non-overlapping boxes
        - Goal condition at final timestep
        """
        # TODO: Add constraints for:
        # 1. Initial conditions
        # 2. Player movement
        # 3. Box movement (push rules)
        # 4. Non-overlap constraints
        # 5. Goal conditions
        # 6. Other conditions
        #Initialise player and boxes
        px,py = self.player_start
        for b in self.boxes:
            bid,x,y=b
            self.cnf.append([self.var_box(b, x, y, 0)])

        self.cnf.append([self.var_player(px, py, 0)])
        
        for t in range(self.T + 1):
            # Each entity must be in exactly one place
            player_locations = [self.var_player(x, y, t) for x in range(self.N) for y in range(self.M) if self.grid[x][y] != '#']
            self.cnf.append(player_locations)
            for i in range(len(player_locations)):
                for j in range(i + 1, len(player_locations)):
                    self.cnf.append([-player_locations[i], -player_locations[j]])

            for b in self.boxes:
                box_locations = [self.var_box(b, x, y, t) for x in range(self.N) for y in range(self.M) if self.grid[x][y] != '#']
                self.cnf.append(box_locations)
                for i in range(len(box_locations)):
                    for j in range(i + 1, len(box_locations)):
                        self.cnf.append([-box_locations[i], -box_locations[j]])

        #No two boxes in one cell
        for t in range(1,self.T+1):
                for x in range(self.N):
                    for y in range(self.M):
                          if self.grid[x][y] == '#': continue

                          for b in self.boxes:
                              for b1 in self.boxes:
                                  if(b!=b1):
                                        self.cnf.append([-self.var_box(b, x, y, t), -self.var_box(b1, x, y, t)])
        #Player should never be in the same cell as a box
        for t in range(1,self.T+1):
            for x in range(self.N):
                for y in range(self.M):
                    if self.grid[x][y] == '#': continue

                    for b in self.boxes:
                        self.cnf.append([-self.var_player(x, y, t), -self.var_box(b, x, y, t)])
        #At time T all boxes must be on goals (Goal-condition)
        for b in self.boxes:
            self.cnf.append([self.var_box(b, x, y, self.T) for (x, y) in self.goals])
        def check_bounds(x, y):
            return 0 <= x < self.N and 0 <= y < self.M and self.grid[x][y] != '#'

        directions = [ (-1, 0),  (1, 0),  (0, -1),  (0, 1)]
        #Transition constraints from time t to time t+1

        #Player movement
        for t in range(self.T):
            for x in range(self.N):
                for y in range(self.M):
                    if self.grid[x][y] == '#': continue
                    # Player must be either in the same position or moved to a neighbouring cell

                    clause =[]
                    clause.append(-self.var_player(x, y, t))
                    clause.append(self.var_player(x, y, t+1))


                    for d in directions:
                        nx, ny = x + d[0], y + d[1]
                        if(check_bounds(nx,ny)):
                             clause.append(self.var_player(nx, ny, t + 1))
                    self.cnf.append(clause)
                    
        #Blocks will move in a direction only if player is pushing them
        for t in range(self.T):
            for x in range(self.N):
                for y in range(self.M):
                   for b in self.boxes:
                      if self.grid[x][y] == '#': continue 
                      clause = []
                      #Box must be either in the same position or moved to a neighbouring cell
                      clause.append(-self.var_box(b, x, y, t))
                      clause.append(self.var_box(b, x, y, t+1))
                      for d in directions:
                          nx, ny = x + d[0], y + d[1]
                          if(check_bounds(nx,ny)):
                             clause.append(self.var_box(b, nx, ny, t + 1))
                      self.cnf.append(clause)       
                      for d in directions:

                      #Assume player is at (ox,oy) at time t
                          ox, oy = x - d[0], y - d[1]
                          nx, ny = x + d[0], y + d[1]
                          if not check_bounds(nx, ny):continue
                          
                          if not check_bounds(ox,oy) :
                                #Box cannot move if there is no space for player to push from
                                self.cnf.append([-self.var_box(b, x, y, t), -self.var_box(b, nx,ny, t+1)])
                                continue
                          #If the box moves, the player must have pushed it
                          self.cnf.append([-self.var_box(b, x, y, t), -self.var_box(b, nx,ny, t+1), self.var_player(x, y, t+1)])
                          self.cnf.append([-self.var_box(b, x, y, t), -self.var_box(b, nx,ny, t+1), self.var_player(ox, oy, t)])

                     #If the box does not move, then the player can't push it                     
                      for d in directions:
                        ox, oy = x - d[0], y - d[1]
                        if(check_bounds(ox,oy)):
                            self.cnf.append([-self.var_box(b, x, y, t), -self.var_box(b, x,y, t+1), -self.var_player(ox, oy, t), -self.var_player(x, y, t+1)])
           
        return self.cnf


                             

def decode(model, encoder):
    """
    Decode SAT model into list of moves ('U', 'D', 'L', 'R').

    Args:
        model (list[int]): Satisfying assignment from SAT solver.
        encoder (SokobanEncoder): Encoder object with grid info.

    Returns:
        list[str]: Sequence of moves.
    """
    N, M, T = encoder.N, encoder.M, encoder.T
    moves = []
    player_pos = [None] * (T + 1)
    offset = (T + 1) * N * M
    for val in model:
        if 0 < val <= offset:  # Uniquely identifies player variables, based on the encoding scheme above
            var_id = val - 1
            t = var_id // (N * M)
            pos = var_id % (N * M)
            x, y = pos // M, pos % M
            player_pos[t] = (x, y)
    # Generate move sequence from player positions
    for t in range(T):
        if player_pos[t] is None or player_pos[t+1] is None:
            continue
        cur_pos = player_pos[t]
        next_pos = player_pos[t + 1]
        cx, cy = cur_pos
        nx, ny = next_pos
        if (cx, cy) == (nx, ny):
            continue
        if (nx, ny) == (cx - 1, cy): moves.append('U')
        elif (nx, ny) == (cx + 1, cy): moves.append('D')
        elif (nx, ny) == (cx, cy - 1): moves.append('L')
        elif (nx, ny) == (cx, cy + 1): moves.append('R')
    return moves
    


def solve_sokoban(grid, T):
    """
    DO NOT MODIFY THIS FUNCTION.

    Solve Sokoban using SAT encoding.

    Args:
        grid (list[list[str]]): Sokoban grid.
        T (int): Max number of steps allowed.

    Returns:
        list[str] or "unsat": Move sequence or unsatisfiable.
    """
    encoder = SokobanEncoder(grid, T)
    cnf = encoder.encode()

    with Solver(name='g3') as solver:
        solver.append_formula(cnf)
        if not solver.solve():
            return -1

        model = solver.get_model()
        if not model:
            return -1

        return decode(model, encoder)