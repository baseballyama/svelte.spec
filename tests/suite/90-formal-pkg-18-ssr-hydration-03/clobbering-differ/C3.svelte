<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f102","value":{"undefined":true}}, true);
	p.call(hydratable, "k", {"label":"f103","value":null}, true);
	await p.sleep(100);
</script>

<p>C3</p>
