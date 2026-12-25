<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f134","value":{"undefined":true}}, true);
	p.call(hydratable, "k", {"label":"f135","value":{"undefined":true}}, true);
	await p.sleep(100);
</script>

<p>C3</p>
