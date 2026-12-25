<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f132","value":{"num":"NaN"}}, true);
	p.call(hydratable, "k", {"label":"f133","value":{"num":"NaN"}}, true);
	await p.sleep(100);
</script>

<p>C2</p>
