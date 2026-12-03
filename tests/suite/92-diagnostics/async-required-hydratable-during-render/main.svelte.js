// A module of the implementation under test, used to locate its package, and the compiled
// component (client or server build, according to the graph this module was compiled for).
export const runtime = import.meta.resolve('svelte');
export const component = import.meta.resolve('./Child.svelte');
