<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(8411).then(() => {
		p.call(hydratable, "l", {"label":"f3083","value":{"num":"1"}}, true);
	}).catch(() => {});
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f3084","throws":"t2"}, true);
		p.call(hydratable, "m", {"label":"f3085","value":{"num":"1"}}, true);
		p.call(hydratable, "l", {"label":"f3086","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f3087","value":"v1"}, true);
	};
	p.fns.g();
	void (async () => {
		p.call(hydratable, "k", {"label":"f3088","value":{"arr":["v0",{"obj":[["a","v0"]]}]}}, false);
		p.call(hydratable, "m", {"label":"f3089","value":{"promise":140550,"value":{"arr":["v1"]}}}, true);
		await p.sleep(7915);
		p.call(hydratable, "l", {"label":"f3090","value":"v0"}, true);
	})().catch(() => {});
</script>

<p>C8</p>
