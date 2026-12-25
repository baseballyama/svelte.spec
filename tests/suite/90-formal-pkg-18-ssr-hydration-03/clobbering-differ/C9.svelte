<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f114","value":{"set":["a"]}}, true);
	p.call(hydratable, "k", {"label":"f115","value":{"arr":["a"]}}, true);
	await p.sleep(100);
</script>

<p>C9</p>
