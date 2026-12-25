<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"promise":242383,"value":{"arr":["v0"]}}]]}}, true);
		p.call(hydratable, "l", {"label":"","value":{"promise":552740,"value":{"arr":[{"promise":219401,"value":{"arr":["v0"]}}]}}}, true);
		p.call(hydratable, "l", {"label":"","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"","value":{"promise":386509,"value":{"arr":["v0"]}}}, true);
	};
	p.fns.g();
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"promise":818754,"value":{"arr":["v1"]}}}, true);
	})().catch(() => {});
	p.call(hydratable, "m", {"label":"","value":{"obj":[["a",{"arr":["v1","v0"]}]]}}, true);
</script>

<p>C2</p>
