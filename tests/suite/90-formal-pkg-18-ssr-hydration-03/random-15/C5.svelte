<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f3066","value":{"promise":533687,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
		p.call(hydratable, "k", {"label":"f3067","value":{"arr":[{"count":true},{"promise":70461,"value":{"arr":["v0"]}}]}}, true);
		p.call(hydratable, "m", {"label":"f3068","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"f3069","value":{"arr":[{"count":true},"v0"]}}, true);
		p.call(hydratable, "l", {"label":"f3070","value":"v1"}, true);
	};
	p.fns.g();
	void p.sleep(1555).then(() => {
		p.call(hydratable, "l", {"label":"f3071","value":{"arr":[{"obj":[["a","v0"]]},{"promise":954504,"value":{"arr":["v0"]}}]}}, true);
	}).catch(() => {});
</script>

<p>C5</p>
