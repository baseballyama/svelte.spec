<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "l", {"label":"","value":{"obj":[["a",{"promise":661853,"value":{"arr":[{"num":"1"}]}}]]}}, true);
		p.call(hydratable, "l", {"label":"","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	};
	p.fns.h();
	await p.sleep(968130);
	p.call(hydratable, "k", {"label":"","value":{"obj":[["a",{"num":"1"}]]}}, true);
</script>

<p>C10</p>
