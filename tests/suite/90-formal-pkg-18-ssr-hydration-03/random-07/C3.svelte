<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1801","value":{"obj":[["a","v1"]]}}, true);
	p.call(hydratable, "m", {"label":"f1802","value":"v0"}, false);
</script>

<p>C3</p>
