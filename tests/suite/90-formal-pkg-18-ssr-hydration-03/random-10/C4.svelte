<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	await p.sleep(358787);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f2441","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f2442","value":{"count":true}}, true);
		p.call(hydratable, "m", {"label":"f2443","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f2444","value":{"obj":[["a",{"promise":731347,"value":{"arr":["v0"]}}]]}}, true);
		p.call(hydratable, "m", {"label":"f2445","value":"v0"}, true);
	};
	p.fns.h();
	await p.sleep(656186);
	p.call(hydratable, "k", {"label":"f2446","value":{"arr":[{"num":"0"},{"obj":[["a","v0"]]}]}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C4</p>
<C5 {ready} />
<C6 {ready} />
<C7 {ready} />
