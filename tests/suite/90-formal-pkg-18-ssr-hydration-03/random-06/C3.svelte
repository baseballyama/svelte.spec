<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1514","value":{"num":"1"}}, true);
	p.start(render(C6));
	await p.sleep(92126);
	p.call(hydratable, "m", {"label":"f1515","value":{"obj":[["a","v0"]]}}, true);
	p.call(hydratable, "l", {"label":"f1516","value":{"obj":[["a","v1"]]}}, false);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C3</p>
<C4 {ready} />
