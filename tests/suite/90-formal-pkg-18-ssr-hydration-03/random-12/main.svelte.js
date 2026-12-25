import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C8 from './C8.svelte';
import C16 from './C16.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	p.start(render(C8));
	await p.sleep(337616);
	p.fns.h();
	p.start(render(C16));
	await p.sleep(550360);
	p.fns.h();
}
