<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f84","value":{"promise":35,"rejects":true}}, true);
	await p.sleep(10);
</script>

<p>C9</p>
