<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(651216);
	await p.sleep(589136);
	await p.sleep(500952);
	void (async () => {
		p.call(hydratable, "m", {"label":"f184","value":"v0"}, true);
	})().catch(() => {});
</script>

<p>C5</p>
