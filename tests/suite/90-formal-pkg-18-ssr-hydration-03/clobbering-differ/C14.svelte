<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f124","value":{"arr":[{"promise":5,"value":"x"},{"promise":6,"value":"y"}]}}, true);
	p.call(hydratable, "k", {"label":"f125","value":{"arr":[{"promise":5,"value":"y"},{"promise":6,"value":"x"}]}}, true);
	await p.sleep(100);
</script>

<p>C14</p>
