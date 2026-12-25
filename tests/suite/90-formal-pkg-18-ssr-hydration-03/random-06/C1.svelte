<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f1504","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f1505","value":{"num":"1"}}, true);
		p.call(hydratable, "l", {"label":"f1506","value":{"promise":107429,"value":{"arr":[{"promise":226889,"value":{"arr":[{"num":"0"}]}}]}}}, true);
	};
	p.fns.h();
	p.call(hydratable, "l", {"label":"f1507","value":{"promise":719788,"value":{"arr":[{"num":"1"}]}}}, true);
</script>

<p>C1</p>
