<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"f181","value":{"obj":[["a",{"arr":["v0","v0"]}]]}}, true);
	})().catch(() => {});
	p.call(hydratable, "l", {"label":"f182","value":{"promise":318213,"value":{"arr":[{"promise":666134,"value":{"arr":["v0"]}}]}}}, true);
	void (async () => {
		p.call(hydratable, "l", {"label":"f183","value":{"num":"0"}}, true);
	})().catch(() => {});
</script>

<p>C3</p>
