<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"f1145","value":{"promise":531390,"value":{"arr":[{"count":true}]}}}, true);
	})().catch(() => {});
	void p.sleep(2785).then(() => {
		p.call(hydratable, "k", {"label":"f1146","value":{"promise":476846,"value":{"arr":["v1"]}}}, true);
	}).catch(() => {});
</script>

<p>C2</p>
