<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"f2559","throws":"t2"}, true);
		p.call(hydratable, "l", {"label":"f2560","throws":"t1"}, true);
		p.call(hydratable, "m", {"label":"f2561","value":{"arr":[{"count":true},"v1"]}}, true);
	};
	p.fns.g();
	p.call(hydratable, "k", {"label":"f2562","value":{"promise":814710,"value":{"arr":[{"num":"1"}]}}}, true);
	p.sync(() => render(C8).body);
	p.call(hydratable, "k", {"label":"f2565","value":{"promise":496474,"value":{"arr":[{"promise":629852,"value":{"arr":[{"count":true}]}}]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C5</p>
<C6 {ready} />
