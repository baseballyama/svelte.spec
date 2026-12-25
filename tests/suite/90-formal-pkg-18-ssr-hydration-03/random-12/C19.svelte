<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":{"obj":[["a","v0"]]}}, true);
	p.start(render(C21));
	await p.sleep(272605);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C19</p>
<C20 {ready} />
