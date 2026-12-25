<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f2850","value":{"promise":510854,"value":{"arr":["v0"]}}}, true);
		p.call(hydratable, "m", {"label":"f2851","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f2852","value":{"num":"1"}}, true);
		p.call(hydratable, "k", {"label":"f2853","value":{"promise":51602,"value":{"arr":["v0"]}}}, true);
	};
	p.fns.h();
	await p.sleep(723528);
	await p.sleep(958027);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
