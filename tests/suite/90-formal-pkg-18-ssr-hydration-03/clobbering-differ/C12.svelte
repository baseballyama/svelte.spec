<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f120","value":{"obj":[["p",{"promise":5,"value":"x"}]]}}, true);
	p.call(hydratable, "k", {"label":"f121","value":{"obj":[["p",{"promise":9,"value":"z"}]]}}, true);
	await p.sleep(100);
</script>

<p>C12</p>
