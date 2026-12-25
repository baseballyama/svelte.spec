<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","throws":"t0"}, true);
	await p.sleep(130894);
	await p.sleep(137261);
	p.call(hydratable, "m", {"label":"","value":"v1"}, true);
</script>

<p>C14</p>
