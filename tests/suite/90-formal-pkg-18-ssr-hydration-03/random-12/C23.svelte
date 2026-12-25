<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"arr":["v1","v1"]}}, true);
	p.call(hydratable, "l", {"label":"","value":{"obj":[["a",{"promise":574776,"value":{"arr":["v1"]}}]]}}, true);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	p.call(hydratable, "l", {"label":"","throws":"t0"}, true);
</script>

<p>C23</p>
