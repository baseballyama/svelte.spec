import Root_0 from './Root_0.svelte';
import Root_1 from './Root_1.svelte';
import Root_2 from './Root_2.svelte';
import Root_3 from './Root_3.svelte';
import Root_4 from './Root_4.svelte';
import Root_5 from './Root_5.svelte';
import Root_6 from './Root_6.svelte';
import Root_7 from './Root_7.svelte';
import a from './a.js';
import embed from './embed.js';
import host from './host.js';
import z from './z.js';
import { run } from './record.js';

const programs = [[Root_0, null], [Root_1, a], [Root_2, a], [Root_3, null], [Root_4, null], [Root_5, null], [Root_6, host], [Root_7, host]];
export function test(t, runs) {
	for (const [i, [options, steps]] of runs.entries()) run(t, ...programs[i], options, steps);
}
