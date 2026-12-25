<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"","value":{"promise":761369,"value":{"arr":[{"arr":["v0",{"num":"1"}]}]}}}, true);
		p.call(hydratable, "k", {"label":"","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"","value":{"obj":[["a","v1"]]}}, true);
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
	};
	p.fns.h();
</script>

<p>C20</p>
