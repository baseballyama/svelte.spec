<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f71","value":"inner"}, true);
	p.fns.g();
	await p.sleep(3);
	p.call(hydratable, "k", {"label":"f72","value":"other"}, true);
	p.call(hydratable, "late", {"label":"f73","value":{"promise":50,"value":"v"}}, true);
</script>

<p>C1</p>
