<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f170","value":{"promise":5,"value":"x"}}, true);
	p.call(hydratable, "k", {"label":"","value":{"promise":5,"value":"y"}}, true);
	await p.sleep(100);
</script>

<p>C1</p>
