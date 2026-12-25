<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f106","value":{"big":"1"}}, true);
	p.call(hydratable, "k", {"label":"f107","value":{"num":"1"}}, true);
	await p.sleep(100);
</script>

<p>C5</p>
