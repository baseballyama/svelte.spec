<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f1028","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"f1029","value":{"promise":751835,"value":{"arr":[{"num":"0"}]}}}, true);
		p.call(hydratable, "k", {"label":"f1030","value":"v1"}, true);
	};
	p.fns.h();
	await p.sleep(161206);
</script>

<p>C1</p>
