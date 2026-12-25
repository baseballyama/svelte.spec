<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2890","value":{"arr":[{"promise":811051,"value":{"arr":[{"count":true}]}},{"promise":475124,"value":{"arr":["v0"]}}]}}, true);
	void (async () => {
		p.call(hydratable, "l", {"label":"f2891","value":{"num":"1"}}, false);
		p.call(hydratable, "l", {"label":"f2892","throws":"t2"}, true);
		p.call(hydratable, "l", {"label":"f2893","value":{"count":true}}, true);
		await p.sleep(978);
		p.call(hydratable, "m", {"label":"f2894","value":{"num":"0"}}, true);
	})().catch(() => {});
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2895","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"f2896","value":{"count":true}}, true);
		p.call(hydratable, "k", {"label":"f2897","value":{"promise":665142,"value":{"arr":[{"promise":800462,"value":{"arr":[{"count":true}]}}]}}}, true);
		p.call(hydratable, "m", {"label":"f2898","value":{"obj":[["a",{"num":"0"}]]}}, true);
	};
	p.fns.h();
</script>

<p>C9</p>
