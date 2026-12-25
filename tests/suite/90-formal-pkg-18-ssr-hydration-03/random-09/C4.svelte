<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "l", {"label":"f2235","value":"v0"}, true);
	})().catch(() => {});
	void p.sleep(9401).then(() => {
		p.call(hydratable, "k", {"label":"f2236","throws":"t1"}, true);
	}).catch(() => {});
</script>

<p>C4</p>
