<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"promise":615023,"value":{"arr":["v0"]}}}, true);
	void (async () => {
		p.call(hydratable, "m", {"label":"","value":{"obj":[["a",{"obj":[["a","v0"]]}]]}}, true);
		p.call(hydratable, "m", {"label":"","value":{"promise":188851,"value":{"arr":[{"arr":["v0","v0"]}]}}}, true);
		p.call(hydratable, "k", {"label":"","throws":"t0"}, true);
		p.call(hydratable, "m", {"label":"","value":{"promise":653932,"value":{"arr":["v1"]}}}, true);
		await p.sleep(1454);
		p.call(hydratable, "k", {"label":"","throws":"t0"}, true);
	})().catch(() => {});
	p.call(hydratable, "l", {"label":"","value":"v1"}, true);
	p.call(hydratable, "m", {"label":"","value":{"promise":363186,"value":{"arr":["v1"]}}}, true);
</script>

<p>C9</p>
