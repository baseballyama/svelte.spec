<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2466","value":"v1"}, true);
	p.call(hydratable, "m", {"label":"f2467","throws":"t2"}, true);
</script>

<p>C10</p>
