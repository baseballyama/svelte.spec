<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import { p } from './p.js';
	await p.sleep(84397);
	await p.sleep(652654);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	await p.sleep(732041);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
