<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2213","value":{"promise":463907,"value":{"arr":[{"num":"1"}]}}}, true);
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f2214","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f2215","throws":"t0"}, true);
		p.call(hydratable, "l", {"label":"f2216","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"f2217","throws":"t0"}, true);
		p.call(hydratable, "m", {"label":"f2218","value":{"arr":[{"num":"0"},"v0"]}}, true);
	};
	p.fns.h();
	await p.sleep(479636);
	await p.sleep(605470);
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f2219","throws":"t1"}, true);
		p.call(hydratable, "m", {"label":"f2220","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"f2221","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"f2222","value":{"arr":["v0","v1"]}}, true);
	};
	p.fns.h();
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
