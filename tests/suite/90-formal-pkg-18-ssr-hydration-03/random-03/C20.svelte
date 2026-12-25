<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1083","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"f1084","value":{"promise":75131,"value":{"arr":[{"obj":[["a","v1"]]}]}}}, true);
	p.call(hydratable, "k", {"label":"f1085","throws":"t1"}, true);
	await p.sleep(910344);
	p.call(hydratable, "l", {"label":"f1086","value":"v0"}, true);
</script>

<p>C20</p>
