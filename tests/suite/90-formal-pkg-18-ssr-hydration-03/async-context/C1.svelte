<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f54","value":"first a"}, true);
	await p.sleep(11);
	p.call(hydratable, "e", {"label":"f55","value":"first e"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
