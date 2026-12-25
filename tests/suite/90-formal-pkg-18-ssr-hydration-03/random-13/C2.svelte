<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2859","value":{"arr":[{"promise":6435,"value":{"arr":[{"count":true}]}},"v1"]}}, true);
	p.call(hydratable, "k", {"label":"f2860","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f2861","throws":"t2"}, true);
	p.call(hydratable, "l", {"label":"f2862","value":{"obj":[["a","v0"]]}}, false);
	p.call(hydratable, "m", {"label":"f2863","value":{"arr":["v1",{"arr":["v1","v0"]}]}}, true);
</script>

<p>C2</p>
