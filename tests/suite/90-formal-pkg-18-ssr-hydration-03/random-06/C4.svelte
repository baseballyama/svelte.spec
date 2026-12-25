<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C5 from './C5.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1517","value":"v1"}, true);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f1518","throws":"t1"}, true);
		p.call(hydratable, "m", {"label":"f1519","value":{"arr":["v0",{"num":"1"}]}}, true);
		p.call(hydratable, "m", {"label":"f1520","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"f1521","value":{"arr":[{"promise":468737,"value":{"arr":["v0"]}},"v1"]}}, true);
	};
	p.fns.h();
	p.call(hydratable, "m", {"label":"f1522","value":{"obj":[["a","v0"]]}}, true);
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f1523","value":{"promise":298853,"value":{"arr":[{"num":"1"}]}}}, true);
		p.call(hydratable, "l", {"label":"f1524","throws":"t2"}, true);
		p.call(hydratable, "l", {"label":"f1525","value":{"bad":true}}, true);
	};
	p.fns.h();
	await p.sleep(134026);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C4</p>
<C5 {ready} />
