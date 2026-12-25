<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f112","value":{"obj":[["a","x"]]}}, true);
	p.call(hydratable, "k", {"label":"f113","value":{"map":[["a","x"]]}}, true);
	await p.sleep(100);
</script>

<p>C8</p>
