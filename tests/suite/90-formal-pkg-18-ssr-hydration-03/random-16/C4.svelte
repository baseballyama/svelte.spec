<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	await p.sleep(944237);
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	})().catch(() => {});
	p.call(hydratable, "m", {"label":"","value":{"bad":true}}, true);
</script>

<p>C4</p>
