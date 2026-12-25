<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f1811","value":"v0"}, true);
	void (async () => {
		p.call(hydratable, "m", {"label":"f1812","throws":"t0"}, false);
		p.call(hydratable, "m", {"label":"f1813","value":{"promise":723299,"value":{"arr":[{"arr":["v0",{"count":true}]}]}}}, true);
		p.call(hydratable, "m", {"label":"f1814","value":{"obj":[["a",{"count":true}]]}}, false);
		p.call(hydratable, "k", {"label":"f1815","value":{"promise":107750,"value":{"arr":[{"arr":["v0","v1"]}]}}}, true);
		await p.sleep(1102);
		p.call(hydratable, "l", {"label":"f1816","value":{"obj":[["a","v1"]]}}, false);
	})().catch(() => {});
</script>

<p>C7</p>
