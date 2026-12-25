<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1503","value":{"num":"0"}}, true);
	await p.sleep(35139);
	p.start(render(C1));
	await p.sleep(166493);
	await p.sleep(233688);
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f1508","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"f1509","value":{"count":true}}, true);
		p.call(hydratable, "l", {"label":"f1510","value":{"obj":[["a",{"obj":[["a",{"num":"0"}]]}]]}}, true);
		p.call(hydratable, "l", {"label":"f1511","value":{"num":"0"}}, true);
	};
	p.fns.g();
</script>

<p>C0</p>
