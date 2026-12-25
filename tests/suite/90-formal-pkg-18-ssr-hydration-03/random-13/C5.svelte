<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2874","value":{"obj":[["a","v1"]]}}, true);
	await p.sleep(711158);
	await p.sleep(513008);
	p.call(hydratable, "m", {"label":"f2875","value":"v0"}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f2876","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"f2877","value":{"promise":765123,"value":{"arr":[{"num":"1"}]}}}, true);
		p.call(hydratable, "k", {"label":"f2878","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"f2879","throws":"t1"}, true);
		p.call(hydratable, "m", {"label":"f2880","value":"v1"}, true);
		await p.sleep(5089);
		p.call(hydratable, "l", {"label":"f2881","value":{"promise":660175,"value":{"arr":["v0"]}}}, true);
	})().catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C5</p>
<C6 {ready} />
<C7 {ready} />
<C8 {ready} />
