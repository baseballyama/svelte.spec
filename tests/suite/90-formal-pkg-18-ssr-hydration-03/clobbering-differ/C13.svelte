<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f122","value":{"promise":5,"value":{"obj":[["q",{"promise":20,"value":"x"}]]}}}, true);
	p.call(hydratable, "k", {"label":"f123","value":{"promise":5,"value":{"obj":[["q",{"promise":20,"value":"y"}]]}}}, true);
	await p.sleep(100);
</script>

<p>C13</p>
