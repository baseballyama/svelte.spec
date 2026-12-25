<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(4);
	p.call(hydratable, "b", {"label":"f58","value":"first b"}, true);
</script>

<p>C3</p>
