<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2885","throws":"t1"}, true);
	void p.sleep(2313).then(() => {
		p.call(hydratable, "k", {"label":"f2886","value":{"arr":["v0",{"promise":3692,"value":{"arr":[{"num":"0"}]}}]}}, true);
	}).catch(() => {});
</script>

<p>C7</p>
