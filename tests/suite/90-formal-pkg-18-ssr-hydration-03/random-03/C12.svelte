<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(824690);
	p.call(hydratable, "m", {"label":"f1061","value":{"promise":329920,"value":{"arr":["v1"]}}}, true);
</script>

<p>C12</p>
