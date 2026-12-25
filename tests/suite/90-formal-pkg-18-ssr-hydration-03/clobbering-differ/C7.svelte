<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f110","value":{"obj":[["a","x"]]}}, true);
	p.call(hydratable, "k", {"label":"f111","value":{"obj":[["b","x"]]}}, true);
	await p.sleep(100);
</script>

<p>C7</p>
