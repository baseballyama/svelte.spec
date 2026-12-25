<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"obj":[["a","v0"]]}]]}}, true);
	p.call(hydratable, "l", {"label":"","value":{"promise":676213,"value":{"arr":["v0"]}}}, true);
	p.call(hydratable, "k", {"label":"","throws":"t2"}, true);
</script>

<p>C8</p>
