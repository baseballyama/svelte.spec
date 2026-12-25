<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(221235);
	p.call(hydratable, "m", {"label":"f2447","value":{"promise":335829,"value":{"arr":[{"promise":402798,"value":{"arr":[{"count":true}]}}]}}}, true);
	p.call(hydratable, "k", {"label":"f2448","value":"v1"}, true);
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f2449","value":{"count":true}}, true);
		p.call(hydratable, "k", {"label":"f2450","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"f2451","value":"v0"}, true);
	};
	p.fns.h();
</script>

<p>C5</p>
