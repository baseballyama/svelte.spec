<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(450140);
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"","value":{"arr":[{"num":"1"},"v1"]}}, true);
		p.call(hydratable, "m", {"label":"","throws":"t1"}, false);
		p.call(hydratable, "k", {"label":"","value":{"promise":493698,"value":{"arr":["v0"]}}}, true);
		await p.sleep(476);
		p.call(hydratable, "k", {"label":"","value":{"promise":577571,"value":{"arr":[{"arr":["v0","v0"]}]}}}, true);
	})().catch(() => {});
	await p.sleep(84827);
	await p.sleep(145273);
	await p.sleep(602009);
</script>

<p>C0</p>
