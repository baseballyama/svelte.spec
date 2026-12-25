<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C3 from './C3.svelte';
	import { p } from './p.js';
	await p.sleep(448326);
	p.start(render(C3));
	await p.sleep(969631);
</script>

<p>C2</p>
