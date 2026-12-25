<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f66","value":"C"}, true);
	await p.sleep(1);
	p.call(hydratable, "k", {"label":"f67","value":"C"}, true);
	await p.sleep(30);
	p.call(hydratable, "k", {"label":"f68","value":"C"}, true);
</script>

<p>C3</p>
