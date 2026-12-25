<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2553","throws":"t0"}, true);
	p.call(hydratable, "l", {"label":"f2554","value":{"arr":[{"num":"0"},{"obj":[["a",{"count":true}]]}]}}, true);
	void p.sleep(7874).then(() => {
		p.call(hydratable, "k", {"label":"f2555","value":{"promise":681282,"value":{"arr":[{"arr":[{"num":"0"},"v0"]}]}}}, false);
	}).catch(() => {});
	await p.sleep(411770);
	p.start(render(C4));
	await p.sleep(615658);
</script>

<p>C3</p>
