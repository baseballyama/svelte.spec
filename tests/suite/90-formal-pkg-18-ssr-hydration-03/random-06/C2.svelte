<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1512","value":{"count":true}}, true);
	p.call(hydratable, "m", {"label":"f1513","throws":"t2"}, true);
</script>

<p>C2</p>
