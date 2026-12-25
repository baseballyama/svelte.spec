<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":{"arr":[{"promise":220039,"value":{"arr":["v0"]}},{"num":"1"}]}}, true);
	p.call(hydratable, "k", {"label":"","throws":"t2"}, true);
	p.call(hydratable, "m", {"label":"","value":{"promise":783022,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
</script>

<p>C3</p>
