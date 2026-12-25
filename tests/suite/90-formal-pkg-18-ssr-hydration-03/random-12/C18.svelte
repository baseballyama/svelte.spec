<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"","throws":"t2"}, true);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
</script>

<p>C18</p>
