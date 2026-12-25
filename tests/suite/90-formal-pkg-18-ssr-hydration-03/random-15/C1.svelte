<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	p.sync(() => render(C2).body);
	await p.sleep(634426);
	p.call(hydratable, "l", {"label":"f3065","value":{"count":true}}, true);
</script>

<p>C1</p>
