<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f2223","value":{"promise":430439,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
		p.call(hydratable, "k", {"label":"f2224","value":{"count":true}}, true);
		p.call(hydratable, "m", {"label":"f2225","value":{"promise":187818,"value":{"arr":[{"num":"0"}]}}}, true);
	};
	p.fns.h();
	p.call(hydratable, "m", {"label":"f2226","value":{"promise":229913,"value":{"arr":[{"promise":132490,"value":{"arr":[{"count":true}]}}]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
<C4 {ready} />
<C5 {ready} />
