import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C3 from './C3.svelte';
import C5 from './C5.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2542","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2543","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	await p.sleep(924913);
	p.fns.h();
	p.start(render(C3));
	p.start(render(C5));
	await p.sleep(573285);
	p.fns.h();
}
