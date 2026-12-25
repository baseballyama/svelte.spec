<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f21","throws":"no"}, true);
	p.call(hydratable, "k", {"label":"f22","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f23","value":{"arr":[{"bad":true}]}}, true);
	p.call(hydratable, "k", {"label":"f24","throws":"again"}, true);
	await p.sleep(5);
	p.call(hydratable, "k", {"label":"f25","throws":"later"}, true);
	p.call(hydratable, "k", {"label":"f26","value":{"count":true}}, true);
	p.call(hydratable, "other", {"label":"f27","value":{"obj":[["n",{"count":true}],["p",{"promise":3,"value":"x"}]]}}, true);
	await p.sleep(10);
	p.call(hydratable, "third", {"label":"f28","value":{"count":true}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
