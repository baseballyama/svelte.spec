<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "l", {"label":"","value":{"num":"1"}}, true);
	})().catch(() => {});
	p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"arr":["v0","v0"]}]]}}, true);
	};
	p.fns.g();
	await p.sleep(322862);
</script>

<p>C15</p>
