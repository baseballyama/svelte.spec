<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f3063","throws":"t1"}, true);
	p.call(hydratable, "k", {"label":"f3064","throws":"t0"}, true);
</script>

<p>C2</p>
