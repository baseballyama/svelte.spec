<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f179","throws":"t2"}, true);
	await p.sleep(115997);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
<C4 {ready} />
<C5 {ready} />
