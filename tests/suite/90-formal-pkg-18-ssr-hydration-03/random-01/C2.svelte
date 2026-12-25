<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f180","value":{"obj":[["a",{"promise":337733,"value":{"arr":["v0"]}}]]}}, true);
	await p.sleep(82062);
	await p.sleep(567390);
</script>

<p>C2</p>
