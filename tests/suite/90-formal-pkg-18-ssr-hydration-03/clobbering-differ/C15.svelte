<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f126","value":"1"}, true);
	p.call(hydratable, "k", {"label":"f127","value":{"bool":true}}, true);
	await p.sleep(100);
</script>

<p>C15</p>
