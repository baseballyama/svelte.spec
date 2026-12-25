<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(876766);
	await p.sleep(947366);
	p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	await p.sleep(2697);
	await p.sleep(931209);
</script>

<p>C5</p>
