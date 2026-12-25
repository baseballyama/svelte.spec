<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C13 from './C13.svelte';
	import { p } from './p.js';
	await p.sleep(324419);
	await p.sleep(191853);
	await p.sleep(945828);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
<C13 {ready} />
