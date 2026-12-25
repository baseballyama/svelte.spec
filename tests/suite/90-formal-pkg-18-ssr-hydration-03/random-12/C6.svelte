<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	})().catch(() => {});
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	})().catch(() => {});
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"promise":46740,"value":{"arr":["v1"]}}}, true);
	})().catch(() => {});
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "k", {"label":"","value":{"arr":["v1",{"promise":544912,"value":{"arr":["v0"]}}]}}, true);
	};
	p.fns.g();
</script>

<p>C6</p>
