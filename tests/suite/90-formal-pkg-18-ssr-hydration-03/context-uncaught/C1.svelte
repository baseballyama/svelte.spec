<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g();
	p.call(hydratable, "c", {"label":"f45","value":"x"}, true);
</script>

<p>C1</p>
