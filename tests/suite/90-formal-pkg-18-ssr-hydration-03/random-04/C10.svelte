<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	p.call(hydratable, "m", {"label":"","value":"v1"}, true);
	p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"arr":["v0","v0"]}]]}}, true);
</script>

<p>C10</p>
