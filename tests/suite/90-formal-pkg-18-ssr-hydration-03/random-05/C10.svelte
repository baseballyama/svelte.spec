<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(119003);
	void (async () => {
		p.call(hydratable, "l", {"label":"f1168","value":"v0"}, true);
	})().catch(() => {});
	await p.sleep(544588);
	void (async () => {
		p.call(hydratable, "l", {"label":"f1169","value":{"promise":937288,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
	})().catch(() => {});
	await p.sleep(107855);
</script>

<p>C10</p>
