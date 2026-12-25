<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(918734);
	p.call(hydratable, "k", {"label":"f3091","value":{"count":true}}, false);
</script>

<p>C10</p>
