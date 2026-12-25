<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"arr":["v0","v1"]}}, true);
		p.call(hydratable, "m", {"label":"","value":{"obj":[["a",{"arr":["v0","v1"]}]]}}, true);
		await p.sleep(3040);
		p.call(hydratable, "k", {"label":"","value":{"bad":true}}, true);
	})().catch(() => {});
	void p.sleep(8145).then(() => {
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	}).catch(() => {});
	await p.sleep(213278);
</script>

<p>C16</p>
