<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2882","value":{"obj":[["a",{"obj":[["a",{"count":true}]]}]]}}, true);
	p.call(hydratable, "l", {"label":"f2883","throws":"t2"}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f2884","value":{"num":"1"}}, true);
	})().catch(() => {});
	await p.sleep(954515);
</script>

<p>C6</p>
