<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f46","value":"first a"}, true);
	await p.sleep(5);
	p.call(hydratable, "a", {"label":"f47","value":"first a"}, true);
	p.call(hydratable, "b", {"label":"f48","value":"first b"}, true);
	void (async () => {
		p.call(hydratable, "c", {"label":"f49","value":"first c"}, true);
		await p.sleep(7);
		p.call(hydratable, "b", {"label":"f50","value":"first b"}, true);
	})().catch(() => {});
	void p.sleep(8).then(() => {
		p.call(hydratable, "c", {"label":"f51","value":"first c"}, true);
	}).catch(() => {});
	p.sync(() => render(C4).body);
	await p.sleep(20);
	p.call(hydratable, "d", {"label":"f53","value":"first d"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
<C3 {ready} />
