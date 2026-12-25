<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f130","value":{"num":"-0"}}, true);
	p.call(hydratable, "k", {"label":"f131","value":{"num":"-0"}}, true);
	await p.sleep(100);
</script>

<p>C1</p>
