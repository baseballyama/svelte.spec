<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import { p } from './p.js';
	p.start(render(C5));
	await p.sleep(209738);
	p.call(hydratable, "m", {"label":"f3072","value":{"num":"1"}}, true);
	p.call(hydratable, "m", {"label":"f3073","throws":"t2"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C3</p>
<C4 {ready} />
