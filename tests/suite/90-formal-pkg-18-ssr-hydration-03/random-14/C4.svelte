<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2956","throws":"t2"}, true);
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2957","value":{"obj":[["a","v1"]]}}, true);
		p.call(hydratable, "k", {"label":"f2958","value":{"promise":766043,"value":{"arr":[{"obj":[["a",{"count":true}]]}]}}}, true);
		p.call(hydratable, "m", {"label":"f2959","value":{"promise":192608,"value":{"arr":["v1"]}}}, true);
		p.call(hydratable, "m", {"label":"f2960","value":"v0"}, true);
	};
	p.fns.g();
	await p.sleep(76746);
</script>

<p>C4</p>
