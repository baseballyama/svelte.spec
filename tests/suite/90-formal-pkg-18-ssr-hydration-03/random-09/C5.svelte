<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "m", {"label":"f2237","value":"v1"}, true);
	})().catch(() => {});
	p.call(hydratable, "l", {"label":"f2238","throws":"t1"}, true);
	p.call(hydratable, "l", {"label":"f2239","value":"v1"}, true);
	await p.sleep(159240);
</script>

<p>C5</p>
