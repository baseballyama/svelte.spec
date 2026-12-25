<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"num":"1"}}, true);
	p.call(hydratable, "k", {"label":"","value":{"promise":14402,"value":{"arr":["v1"]}}}, true);
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"","value":{"arr":[{"obj":[["a","v0"]]},{"promise":9032,"value":{"arr":["v1"]}}]}}, true);
</script>

<p>C7</p>
