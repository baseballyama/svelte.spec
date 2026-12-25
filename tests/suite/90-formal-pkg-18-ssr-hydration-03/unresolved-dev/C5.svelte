<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f89","value":{"promise":4,"value":{"obj":[["in",{"promise":60,"value":"x"}]]}}}, true);
	await p.sleep(10);
</script>

<p>C5</p>
