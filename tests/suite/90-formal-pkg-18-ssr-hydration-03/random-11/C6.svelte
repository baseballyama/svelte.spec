<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	p.start(render(C7));
	await p.sleep(595253);
	p.call(hydratable, "m", {"label":"f2569","value":"v1"}, true);
</script>

<p>C6</p>
