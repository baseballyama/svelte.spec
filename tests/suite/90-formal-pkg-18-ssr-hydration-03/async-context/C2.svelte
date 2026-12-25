<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(2);
	p.call(hydratable, "d", {"label":"f56","value":"first d"}, true);
	p.call(hydratable, "e", {"label":"f57","value":"first e"}, true);
</script>

<p>C2</p>
