<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f1","throws":"no"}, true);
	p.call(hydratable, "k", {"label":"f2","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f3","value":{"arr":[{"bad":true}]}}, true);
	p.call(hydratable, "k", {"label":"f4","throws":"again"}, true);
	await p.sleep(5);
	p.call(hydratable, "k", {"label":"f5","throws":"later"}, true);
	p.call(hydratable, "k", {"label":"f6","value":{"count":true}}, true);
	p.call(hydratable, "other", {"label":"f7","value":{"obj":[["n",{"count":true}],["p",{"promise":3,"value":"x"}]]}}, true);
	await p.sleep(10);
	p.call(hydratable, "third", {"label":"f8","value":{"count":true}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
