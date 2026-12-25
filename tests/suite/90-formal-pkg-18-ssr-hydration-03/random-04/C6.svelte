<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import { p } from './p.js';
	await p.sleep(438022);
	await p.sleep(369126);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C6</p>
<C7 {ready} />
<C8 {ready} />
