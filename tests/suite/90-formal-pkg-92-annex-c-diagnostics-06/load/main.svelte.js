// Locates the implementation under test and the program, whose imports are compiled for this graph.
export const runtime = import.meta.resolve('svelte');
export const program = import.meta.resolve('./program.js');
