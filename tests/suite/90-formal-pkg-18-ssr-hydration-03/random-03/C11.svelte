<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f1052","value":{"bad":true}}, true);
		p.call(hydratable, "l", {"label":"f1053","value":{"promise":83048,"value":{"arr":["v0"]}}}, true);
		p.call(hydratable, "k", {"label":"f1054","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"f1055","throws":"t2"}, true);
	};
	p.fns.g();
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f1056","value":{"promise":304947,"value":{"arr":[{"arr":[{"count":true},"v1"]}]}}}, true);
		p.call(hydratable, "l", {"label":"f1057","value":{"promise":869737,"value":{"arr":[{"arr":["v1","v0"]}]}}}, true);
		p.call(hydratable, "m", {"label":"f1058","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"f1059","value":{"obj":[["a",{"num":"0"}]]}}, true);
		p.call(hydratable, "k", {"label":"f1060","throws":"t2"}, true);
	};
	p.fns.h();
</script>

<p>C11</p>
