<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f140","value":{"arr":[{"promise":5,"value":"x"},{"promise":60,"value":"y"}]}}, true);
	p.call(hydratable, "k", {"label":"f141","value":{"arr":[{"promise":61,"value":"x"},{"promise":6,"value":"y"}]}}, true);
	await p.sleep(100);
</script>

<p>C6</p>
