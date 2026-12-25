<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"promise":531898,"value":{"arr":["v0"]}}]]}}, true);
	void p.sleep(4180).then(() => {
		p.call(hydratable, "k", {"label":"","value":{"promise":899239,"value":{"arr":["v0"]}}}, true);
	}).catch(() => {});
</script>

<p>C12</p>
