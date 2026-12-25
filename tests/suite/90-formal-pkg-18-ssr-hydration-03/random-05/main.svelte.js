import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C16 from './C16.svelte';
import C19 from './C19.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f1133","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f1134","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	p.start(render(C16));
	p.start(render(C19));
}
