<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C23 from './C23.svelte';
	import { p } from './p.js';
	await p.sleep(258133);
	p.call(hydratable, "m", {"label":"","throws":"t1"}, true);
	p.sync(() => render(C23).body);
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	void p.sleep(1592).then(() => {
		p.call(hydratable, "k", {"label":"","value":{"promise":630174,"value":{"arr":["v0"]}}}, true);
	}).catch(() => {});
</script>

<p>C22</p>
