import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C6 from './C6.svelte';
import C8 from './C8.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2211","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2212","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	await p.sleep(768360);
	p.fns.g();
	p.start(render(C6));
	await p.sleep(954827);
	p.fns.g();
	p.start(render(C8));
}
