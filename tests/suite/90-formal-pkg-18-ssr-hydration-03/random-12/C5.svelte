<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C6 from './C6.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":{"promise":96212,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
	await p.sleep(176813);
	p.call(hydratable, "k", {"label":"","value":{"promise":126731,"value":{"arr":[{"promise":395232,"value":{"arr":["v0"]}}]}}}, true);
	await p.sleep(877410);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C5</p>
<C6 {ready} />
