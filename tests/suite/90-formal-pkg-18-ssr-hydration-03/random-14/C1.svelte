<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	await p.sleep(328826);
	await p.sleep(715114);
	p.call(hydratable, "k", {"label":"f2953","value":"v0"}, true);
	await p.sleep(290395);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
