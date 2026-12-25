<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f59","value":"A"}, true);
	await p.sleep(10);
	p.call(hydratable, "k", {"label":"f60","value":"A"}, true);
	await p.sleep(10);
	p.call(hydratable, "l", {"label":"f61","value":"A"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
