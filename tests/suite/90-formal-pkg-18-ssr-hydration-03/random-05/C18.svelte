<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(6574).then(() => {
		p.call(hydratable, "m", {"label":"f1187","value":"v0"}, true);
	}).catch(() => {});
	p.call(hydratable, "m", {"label":"f1188","value":{"promise":193682,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
	await p.sleep(57091);
</script>

<p>C18</p>
