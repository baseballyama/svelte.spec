<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f104","value":{"num":"NaN"}}, true);
	p.call(hydratable, "k", {"label":"f105","value":{"num":"0"}}, true);
	await p.sleep(100);
</script>

<p>C4</p>
