<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1042","value":{"arr":[{"obj":[["a",{"num":"1"}]]},{"num":"0"}]}}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1043","value":{"arr":[{"arr":[{"num":"1"},{"count":true}]},{"count":true}]}}, true);
		p.call(hydratable, "k", {"label":"f1044","value":"v0"}, true);
		await p.sleep(2958);
		p.call(hydratable, "l", {"label":"f1045","value":{"bad":true}}, true);
	})().catch(() => {});
	p.sync(() => render(C7).body);
	await p.sleep(224022);
</script>

<p>C6</p>
