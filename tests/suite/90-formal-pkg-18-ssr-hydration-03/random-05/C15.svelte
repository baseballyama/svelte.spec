<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1174","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"f1175","value":{"obj":[["a","v1"]]}}, true);
</script>

<p>C15</p>
