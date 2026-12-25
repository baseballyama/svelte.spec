<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f158","value":"a"}, true);
	void (async () => {
		await p.sleep(2);
		p.call(hydratable, "k", {"label":"f159","value":"b"}, true);
	})().catch(() => {});
	await p.sleep(10);
</script>

<p>C4</p>
