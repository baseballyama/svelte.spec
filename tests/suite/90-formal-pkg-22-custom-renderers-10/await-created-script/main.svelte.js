import Root_0 from './Root_0.svelte';
import Root_1 from './Root_1.svelte';
import Root_2 from './Root_2.svelte';
import Root_3 from './Root_3.svelte';
import Root_4 from './Root_4.svelte';
import a from './a.js';
import z from './z.js';
import { runAsync } from './record.js';

const programs = [[Root_0, null], [Root_1, a], [Root_2, a], [Root_3, null], [Root_4, null]];
export async function test(t, runs) {
	for (const [i, [options, steps]] of runs.entries()) await runAsync(t, ...programs[i], options, steps);
}
