<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(416206);
	p.call(hydratable, "k", {"label":"f2460","value":{"count":true}}, true);
	void (async () => {
		p.call(hydratable, "m", {"label":"f2461","throws":"t1"}, true);
		p.call(hydratable, "k", {"label":"f2462","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f2463","throws":"t0"}, true);
		await p.sleep(6479);
		p.call(hydratable, "k", {"label":"f2464","value":{"promise":1728,"value":{"arr":[{"arr":["v0","v0"]}]}}}, true);
	})().catch(() => {});
	await p.sleep(966804);
</script>

<p>C8</p>
