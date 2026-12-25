import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C1 from './C1.svelte';
import C2 from './C2.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.fns.g = () => {
		p.call(hydratable, "g", {"label":"f41","value":"x"}, false);
		p.call(hydratable, "after", {"label":"f42","value":"x"}, true);
	};
	p.sync(() => render(C0).body);
	p.sync(() => render(C1).body);
	p.start(render(C2));
}
