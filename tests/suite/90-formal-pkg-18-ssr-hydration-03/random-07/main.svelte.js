import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C7 from './C7.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f1795","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f1796","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	p.start(render(C1));
	await p.sleep(567856);
	p.fns.h();
	p.start(render(C7));
	await p.sleep(780202);
	p.fns.h();
}
