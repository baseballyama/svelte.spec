<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(336869);
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"f1065","value":{"num":"0"}}, true);
		p.call(hydratable, "m", {"label":"f1066","value":{"promise":263275,"value":{"arr":[{"promise":988816,"value":{"arr":["v1"]}}]}}}, true);
	};
	p.fns.g();
	await p.sleep(687797);
	await p.sleep(253013);
</script>

<p>C10</p>
