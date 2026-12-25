import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C8 from './C8.svelte';
import C9 from './C9.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2430","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2431","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	p.start(render(C8));
	p.start(render(C9));
}
