import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C5 from './C5.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2949","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2950","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	await p.sleep(673416);
	p.fns.g();
	p.start(render(C1));
	await p.sleep(18584);
	p.fns.g();
	p.start(render(C5));
	await p.sleep(200835);
	p.fns.h();
}
