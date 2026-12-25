<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	await p.sleep(735235);
	p.call(hydratable, "k", {"label":"f2954","throws":"t0"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C2</p>
<C3 {ready} />
<C4 {ready} />
