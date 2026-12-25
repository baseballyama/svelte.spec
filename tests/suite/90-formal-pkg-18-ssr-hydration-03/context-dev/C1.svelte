<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "c", {"label":"f33","value":"x"}, false);
</script>

<p>C1</p>
