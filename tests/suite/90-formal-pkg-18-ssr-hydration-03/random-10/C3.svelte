<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"f2440","value":"v1"}, true);
	})().catch(() => {});
	await p.sleep(584216);
</script>

<p>C3</p>
