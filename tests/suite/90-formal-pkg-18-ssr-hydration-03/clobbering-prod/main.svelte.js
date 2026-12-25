import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.start(render(C0));
	p.start(render(C1));
}
