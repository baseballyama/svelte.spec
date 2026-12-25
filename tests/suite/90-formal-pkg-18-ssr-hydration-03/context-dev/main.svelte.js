import { hydratable } from 'svelte';
import { render } from 'svelte/server';
import C0 from './C0.svelte';
import C2 from './C2.svelte';
import C3 from './C3.svelte';
import C4 from './C4.svelte';
import Warm from './Warm.svelte';
import { p } from './p.js';

export const warm = () => render(Warm);

export async function program() {
	p.call(hydratable, "a", {"label":"f31","value":"x"}, true);
	p.sync(() => render(C0).body);
	p.start(render(C2));
	void (async () => {
		p.call(hydratable, "e", {"label":"f37","value":"x"}, true);
		await p.sleep(3);
		p.call(hydratable, "f", {"label":"f38","value":"x"}, true);
	})().catch(() => {});
	void p.sleep(4).then(() => {
		p.call(hydratable, "i", {"label":"f39","value":"x"}, true);
	}).catch(() => {});
	await p.sleep(10);
	p.fns.g();
	p.sync(() => render(C3).body);
	await p.joined(0);
	p.fns.h();
	p.call(hydratable, "l", {"label":"f40","value":"x"}, true);
	p.start(render(C4));
}
