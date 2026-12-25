<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(501590);
	p.call(hydratable, "k", {"label":"","value":{"promise":134558,"value":{"arr":[{"promise":394616,"value":{"arr":[{"num":"0"}]}}]}}}, true);
</script>

<p>C7</p>
