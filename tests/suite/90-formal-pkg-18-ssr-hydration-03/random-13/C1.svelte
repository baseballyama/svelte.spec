<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"f2854","value":{"bad":true}}, true);
		p.call(hydratable, "k", {"label":"f2855","value":{"num":"1"}}, true);
		p.call(hydratable, "l", {"label":"f2856","throws":"t2"}, false);
		p.call(hydratable, "l", {"label":"f2857","value":{"num":"1"}}, false);
		await p.sleep(4299);
		p.call(hydratable, "k", {"label":"f2858","value":{"arr":[{"arr":["v1","v0"]},{"obj":[["a","v1"]]}]}}, true);
	})().catch(() => {});
	p.sync(() => render(C2).body);
</script>

<p>C1</p>
