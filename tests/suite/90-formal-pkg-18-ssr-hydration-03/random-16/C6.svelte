<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"arr":["v0","v0"]}]]}}, true);
	p.call(hydratable, "l", {"label":"","value":{"obj":[["a","v0"]]}}, true);
	p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
</script>

<p>C6</p>
