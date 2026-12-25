import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C2 from './C2.svelte';
import C3 from './C3.svelte';
import C5 from './C5.svelte';
import C6 from './C6.svelte';
import C7 from './C7.svelte';
import C8 from './C8.svelte';
import C9 from './C9.svelte';
import C10 from './C10.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.start(render(C0));
	p.start(render(C2));
	p.start(render(C3));
	p.start(render(C5));
	p.start(render(C6));
	p.start(render(C7));
	p.start(render(C8));
	p.start(render(C9));
	p.start(render(C10));
}
