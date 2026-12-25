<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f118","value":{"promise":5,"value":"x"}}, true);
	p.call(hydratable, "k", {"label":"f119","value":"x"}, true);
	await p.sleep(100);
</script>

<p>C11</p>
