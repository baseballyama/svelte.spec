<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f108","value":{"arr":["a"]}}, true);
	p.call(hydratable, "k", {"label":"f109","value":{"arr":["a","b"]}}, true);
	await p.sleep(100);
</script>

<p>C6</p>
