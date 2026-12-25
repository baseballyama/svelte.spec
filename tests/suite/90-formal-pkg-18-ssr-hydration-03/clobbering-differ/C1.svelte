<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f98","value":{"num":"1"}}, true);
	p.call(hydratable, "k", {"label":"f99","value":"1"}, true);
	await p.sleep(100);
</script>

<p>C1</p>
