<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	await p.sleep(530450);
	p.call(hydratable, "k", {"label":"f173","value":{"count":true}}, true);
	void p.sleep(5793).then(() => {
		p.call(hydratable, "l", {"label":"f174","value":"v0"}, true);
	}).catch(() => {});
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f175","value":{"obj":[["a",{"arr":[{"num":"0"},{"num":"0"}]}]]}}, true);
		p.call(hydratable, "m", {"label":"f176","value":{"arr":[{"num":"1"},"v1"]}}, true);
		p.call(hydratable, "l", {"label":"f177","throws":"t2"}, true);
		p.call(hydratable, "l", {"label":"f178","value":{"bad":true}}, true);
	};
	p.fns.h();
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
