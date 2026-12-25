<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(378872);
	p.call(hydratable, "k", {"label":"f2227","value":"v1"}, true);
	void (async () => {
		p.call(hydratable, "m", {"label":"f2228","value":{"num":"0"}}, true);
	})().catch(() => {});
</script>

<p>C2</p>
