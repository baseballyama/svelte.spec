<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C16 from './C16.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":{"promise":857290,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
	await p.sleep(754768);
	p.call(hydratable, "l", {"label":"","throws":"t2"}, true);
	await p.sleep(142523);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C15</p>
<C16 {ready} />
