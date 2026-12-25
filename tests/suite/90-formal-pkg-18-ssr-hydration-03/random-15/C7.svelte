<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f3078","throws":"t0"}, true);
	p.call(hydratable, "l", {"label":"f3079","value":{"num":"1"}}, false);
	p.call(hydratable, "l", {"label":"f3080","value":{"promise":576732,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
	p.call(hydratable, "m", {"label":"f3081","throws":"t2"}, true);
	p.call(hydratable, "m", {"label":"f3082","value":{"obj":[["a","v0"]]}}, true);
</script>

<p>C7</p>
