<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	await p.sleep(711810);
</script>

<p>C3</p>
