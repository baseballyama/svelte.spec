<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		await p.sleep(2);
		p.call(hydratable, "a", {"label":"f83","value":{"promise":90,"value":"x"}}, true);
	})().catch(() => {});
	await p.sleep(10);
</script>

<p>C8</p>
