<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2551","value":{"count":true}}, true);
	await p.sleep(647311);
	p.call(hydratable, "l", {"label":"f2552","throws":"t0"}, true);
</script>

<p>C2</p>
