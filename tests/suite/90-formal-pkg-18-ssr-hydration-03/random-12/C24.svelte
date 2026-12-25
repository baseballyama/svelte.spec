<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
</script>

<p>C24</p>
