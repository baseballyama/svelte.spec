<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f136","value":{"obj":[["a",{"arr":[null,{"bool":false}]}]]}}, true);
	p.call(hydratable, "k", {"label":"f137","value":{"obj":[["a",{"arr":[null,{"bool":false}]}]]}}, true);
	await p.sleep(100);
</script>

<p>C4</p>
