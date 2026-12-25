<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2556","value":{"count":true}}, true);
	void p.sleep(6257).then(() => {
		p.call(hydratable, "l", {"label":"f2557","value":{"promise":426953,"value":{"arr":["v0"]}}}, true);
	}).catch(() => {});
	await p.sleep(324756);
	void (async () => {
		p.call(hydratable, "l", {"label":"f2558","value":{"obj":[["a",{"obj":[["a",{"num":"0"}]]}]]}}, true);
	})().catch(() => {});
	await p.sleep(196804);
</script>

<p>C4</p>
