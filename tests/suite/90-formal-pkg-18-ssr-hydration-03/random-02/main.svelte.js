import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C2 from './C2.svelte';
import C3 from './C3.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f554","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f555","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	p.start(render(C2));
	await p.sleep(409051);
	p.fns.g();
	p.start(render(C3));
}
