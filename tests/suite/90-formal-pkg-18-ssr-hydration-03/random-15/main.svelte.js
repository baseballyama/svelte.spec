import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C9 from './C9.svelte';
import C10 from './C10.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f3059","value":"v0"}, true);
	};
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f3060","value":{"num":"1"}}, true);
	};
	p.start(render(C0));
	await p.sleep(668460);
	p.fns.h();
	p.start(render(C9));
	p.start(render(C10));
	await p.sleep(60229);
	p.fns.g();
}
