<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f88","value":{"arr":[{"promise":3,"value":"x"},{"promise":30,"value":"y"},{"obj":[["p",{"promise":40,"value":"z"}]]}]}}, true);
	await p.sleep(9);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C3</p>
<C4 {ready} />
