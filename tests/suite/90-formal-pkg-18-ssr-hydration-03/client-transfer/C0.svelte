<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f3269","value":"other"}, true);
	p.call(hydratable, "only other", {"label":"f3270","value":"other"}, true);
</script>

<p>C0</p>
