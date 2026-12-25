<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1173","value":"v0"}, true);
	p.sync(() => render(C15).body);
	p.call(hydratable, "k", {"label":"f1176","value":{"arr":["v0",{"promise":317647,"value":{"arr":["v0"]}}]}}, true);
	void (async () => {
		p.call(hydratable, "l", {"label":"f1177","value":{"arr":["v0","v1"]}}, true);
		p.call(hydratable, "l", {"label":"f1178","value":{"promise":271174,"value":{"arr":[{"promise":289101,"value":{"arr":["v0"]}}]}}}, false);
		p.call(hydratable, "m", {"label":"f1179","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"f1180","value":{"arr":[{"obj":[["a","v1"]]},{"promise":231935,"value":{"arr":[{"count":true}]}}]}}, true);
		await p.sleep(961);
		p.call(hydratable, "m", {"label":"f1181","value":{"obj":[["a",{"promise":482579,"value":{"arr":[{"count":true}]}}]]}}, true);
	})().catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C13</p>
<C14 {ready} />
