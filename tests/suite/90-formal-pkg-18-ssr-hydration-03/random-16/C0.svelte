<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import { p } from './p.js';
	p.start(render(C9));
	await p.sleep(112548);
	p.start(render(C10));
	await p.sleep(827895);
	p.sync(() => render(C11).body);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
