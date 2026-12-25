<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f1526","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"f1527","value":"v0"}, true);
	};
	p.fns.g();
	await p.sleep(208854);
	p.call(hydratable, "k", {"label":"f1528","value":{"arr":[{"arr":["v0","v0"]},{"count":true}]}}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1529","value":{"promise":95996,"value":{"arr":["v0"]}}}, true);
	})().catch(() => {});
</script>

<p>C5</p>
