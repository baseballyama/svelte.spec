<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1807","value":{"obj":[["a",{"arr":["v0","v0"]}]]}}, false);
	p.call(hydratable, "k", {"label":"f1808","throws":"t0"}, true);
	p.call(hydratable, "l", {"label":"f1809","value":"v1"}, true);
	p.call(hydratable, "m", {"label":"f1810","value":{"count":true}}, false);
</script>

<p>C6</p>
