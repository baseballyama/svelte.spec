import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C3 from './C3.svelte';
import C4 from './C4.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2848","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2849","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	await p.sleep(421583);
	p.fns.g();
	p.start(render(C3));
	await p.sleep(743133);
	p.fns.h();
	p.start(render(C4));
	await p.sleep(356011);
	p.fns.h();
}
