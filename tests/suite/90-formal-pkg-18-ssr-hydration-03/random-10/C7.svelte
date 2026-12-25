<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2455","value":"v0"}, true);
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f2456","value":{"promise":844795,"value":{"arr":["v1"]}}}, true);
		p.call(hydratable, "m", {"label":"f2457","value":{"bad":true}}, true);
		p.call(hydratable, "m", {"label":"f2458","value":{"num":"0"}}, true);
		p.call(hydratable, "l", {"label":"f2459","value":{"obj":[["a",{"promise":821514,"value":{"arr":[{"count":true}]}}]]}}, true);
	};
	p.fns.g();
</script>

<p>C7</p>
