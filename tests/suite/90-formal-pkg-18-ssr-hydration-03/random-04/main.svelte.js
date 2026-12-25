import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C4 from './C4.svelte';
import C9 from './C9.svelte';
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
	p.start(render(C4));
	await p.sleep(945952);
	p.fns.g();
	p.start(render(C9));
}
