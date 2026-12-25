<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f80","value":{"promise":70,"value":{"obj":[["in",{"promise":80,"value":"x"}]]}}}, true);
	await p.sleep(10);
</script>

<p>C6</p>
