<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"f562","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"f563","value":{"promise":604395,"value":{"arr":[{"obj":[["a",{"count":true}]]}]}}}, true);
		p.call(hydratable, "l", {"label":"f564","value":{"arr":[{"count":true},"v1"]}}, true);
		p.call(hydratable, "m", {"label":"f565","value":"v1"}, true);
	};
	p.fns.g();
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f566","value":{"num":"0"}}, true);
		p.call(hydratable, "m", {"label":"f567","value":{"promise":187366,"value":{"arr":[{"promise":522253,"value":{"arr":[{"count":true}]}}]}}}, true);
	};
	p.fns.g();
	p.call(hydratable, "m", {"label":"f568","value":"v1"}, false);
	void (async () => {
		p.call(hydratable, "l", {"label":"f569","value":"v0"}, false);
		p.call(hydratable, "k", {"label":"f570","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f571","throws":"t0"}, true);
		p.call(hydratable, "k", {"label":"f572","value":{"obj":[["a","v0"]]}}, true);
		await p.sleep(4317);
		p.call(hydratable, "k", {"label":"f573","value":{"count":true}}, true);
	})().catch(() => {});
	await p.sleep(325383);
</script>

<p>C2</p>
