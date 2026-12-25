<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f100","value":{"num":"0"}}, true);
	p.call(hydratable, "k", {"label":"f101","value":{"num":"-0"}}, true);
	await p.sleep(100);
</script>

<p>C2</p>
