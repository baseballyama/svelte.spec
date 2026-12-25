<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2544","value":{"arr":[{"promise":539242,"value":{"arr":["v0"]}},{"num":"0"}]}}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f2545","throws":"t0"}, true);
		p.call(hydratable, "k", {"label":"f2546","value":{"promise":589644,"value":{"arr":[{"obj":[["a",{"count":true}]]}]}}}, true);
		p.call(hydratable, "m", {"label":"f2547","value":{"arr":[{"promise":370350,"value":{"arr":[{"num":"0"}]}},"v1"]}}, true);
		p.call(hydratable, "k", {"label":"f2548","value":{"count":true}}, true);
		p.call(hydratable, "l", {"label":"f2549","value":{"arr":["v0",{"obj":[["a",{"count":true}]]}]}}, true);
		await p.sleep(7051);
		p.call(hydratable, "k", {"label":"f2550","value":{"bad":true}}, true);
	})().catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
