<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.start(render(C1));
	await p.sleep(369906);
	p.call(hydratable, "m", {"label":"f561","value":"v1"}, true);
</script>

<p>C0</p>
