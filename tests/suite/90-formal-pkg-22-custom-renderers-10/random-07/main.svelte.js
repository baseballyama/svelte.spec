import Root_0 from './C0_0.svelte';
import Root_1 from './C0_1.svelte';
import Root_2 from './C0_2.svelte';
import Root_3 from './C0_3.svelte';
import a from './a.js';
import z from './z.js';
import { run } from './record.js';

const programs = [[Root_0, null], [Root_1, a], [Root_2, z], [Root_3, null]];
export function test(t, runs) {
	for (const [i, [options, steps]] of runs.entries()) run(t, ...programs[i], options, steps);
}
