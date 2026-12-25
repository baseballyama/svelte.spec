<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f142","value":{"promise":5,"value":{"obj":[["q",{"promise":20,"value":"x"}]]}}}, true);
	p.call(hydratable, "k", {"label":"f143","value":{"promise":70,"value":{"obj":[["q",{"promise":7,"value":"x"}]]}}}, true);
	await p.sleep(100);
</script>

<p>C7</p>
