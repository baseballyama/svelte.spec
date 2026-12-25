<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C13 from './C13.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"promise":28956,"value":{"arr":["v1"]}}]]}}, true);
		p.call(hydratable, "l", {"label":"","value":{"obj":[["a",{"obj":[["a","v0"]]}]]}}, true);
		p.call(hydratable, "m", {"label":"","throws":"t1"}, true);
		p.call(hydratable, "k", {"label":"","value":{"promise":877397,"value":{"arr":["v1"]}}}, true);
	};
	p.fns.h();
	await p.sleep(691681);
	await p.sleep(284082);
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "l", {"label":"","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "k", {"label":"","value":{"arr":[{"num":"1"},{"obj":[["a",{"num":"0"}]]}]}}, true);
		await p.sleep(546);
		p.call(hydratable, "m", {"label":"","value":{"arr":["v0","v0"]}}, true);
	})().catch(() => {});
	await p.sleep(893547);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C12</p>
<C13 {ready} />
