<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2434","value":{"obj":[["a",{"count":true}]]}}, true);
	p.call(hydratable, "l", {"label":"f2435","throws":"t1"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
