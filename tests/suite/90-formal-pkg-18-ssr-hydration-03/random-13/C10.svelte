<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2867","value":{"bad":true}}, true);
	p.call(hydratable, "m", {"label":"f2868","value":{"count":true}}, true);
	p.call(hydratable, "l", {"label":"f2869","value":"v1"}, false);
	p.call(hydratable, "m", {"label":"f2870","value":{"promise":535860,"value":{"arr":["v1"]}}}, true);
	p.call(hydratable, "k", {"label":"f2871","throws":"t0"}, true);
</script>

<p>C10</p>
