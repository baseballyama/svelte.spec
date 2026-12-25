<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f2566","value":{"obj":[["a",{"promise":123412,"value":{"arr":["v0"]}}]]}}, true);
		p.call(hydratable, "k", {"label":"f2567","throws":"t1"}, true);
	};
	p.fns.h();
	void (async () => {
		p.call(hydratable, "m", {"label":"f2568","value":{"count":true}}, true);
	})().catch(() => {});
	await p.sleep(694299);
	await p.sleep(925290);
</script>

<p>C7</p>
