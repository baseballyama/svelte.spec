<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C6 from './C6.svelte';
	import { p } from './p.js';
	await p.sleep(386300);
	p.sync(() => render(C6).body);
</script>

<p>C5</p>
