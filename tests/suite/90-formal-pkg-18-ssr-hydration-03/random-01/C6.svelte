<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f185","value":{"promise":330906,"value":{"arr":[{"promise":938177,"value":{"arr":[{"count":true}]}}]}}}, true);
		p.call(hydratable, "m", {"label":"f186","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"f187","value":{"obj":[["a",{"count":true}]]}}, true);
		p.call(hydratable, "m", {"label":"f188","value":{"arr":["v0",{"promise":508308,"value":{"arr":["v0"]}}]}}, true);
		p.call(hydratable, "l", {"label":"f189","value":{"count":true}}, true);
	};
	p.fns.h();
	p.sync(() => render(C7).body);
	await p.sleep(310080);
</script>

<p>C6</p>
