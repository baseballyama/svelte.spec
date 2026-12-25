<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f190","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"f191","value":"v1"}, false);
	p.call(hydratable, "m", {"label":"f192","value":{"arr":[{"obj":[["a","v1"]]},{"arr":["v1","v0"]}]}}, true);
</script>

<p>C7</p>
