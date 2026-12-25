<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","throws":"t1"}, true);
	await p.sleep(975048);
	await p.sleep(556916);
	await p.sleep(713873);
</script>

<p>C11</p>
