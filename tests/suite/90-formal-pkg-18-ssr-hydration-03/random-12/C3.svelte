<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	await p.sleep(135218);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C3</p>
<C4 {ready} />
