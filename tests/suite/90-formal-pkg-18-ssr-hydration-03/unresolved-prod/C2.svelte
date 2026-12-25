<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f77","value":{"promise":1007,"value":"x"}}, true);
	await p.sleep(5);
</script>

<p>C2</p>
