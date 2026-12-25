<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"promise":985673,"value":{"arr":[{"promise":711,"value":{"arr":["v0"]}}]}}}, true);
	})().catch(() => {});
	p.call(hydratable, "k", {"label":"","value":{"promise":78581,"value":{"arr":["v0"]}}}, true);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
</script>

<p>C2</p>
