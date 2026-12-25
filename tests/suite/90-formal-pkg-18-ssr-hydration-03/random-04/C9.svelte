<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C10 from './C10.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"promise":329122,"value":{"arr":[{"promise":607552,"value":{"arr":[{"num":"0"}]}}]}}}, true);
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a","v1"]]}}, false);
	p.sync(() => render(C10).body);
	p.call(hydratable, "m", {"label":"","value":{"arr":["v1","v0"]}}, true);
	await p.sleep(95296);
</script>

<p>C9</p>
