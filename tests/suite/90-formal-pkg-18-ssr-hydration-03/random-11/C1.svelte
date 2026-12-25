<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	p.start(render(C2));
	await p.sleep(742359);
	await p.sleep(998171);
</script>

<p>C1</p>
