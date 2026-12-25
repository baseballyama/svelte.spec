<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	void p.sleep(5012).then(() => {
		p.call(hydratable, "m", {"label":"","value":{"promise":972343,"value":{"arr":["v0"]}}}, true);
	}).catch(() => {});
	await p.sleep(118755);
	await p.sleep(990165);
	p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	p.sync(() => render(C7).body);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
<C3 {ready} />
<C5 {ready} />
