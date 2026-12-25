<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(2029).then(() => {
		p.call(hydratable, "k", {"label":"","value":"v1"}, true);
	}).catch(() => {});
	p.call(hydratable, "k", {"label":"","throws":"t1"}, true);
	await p.sleep(279063);
	await p.sleep(174687);
</script>

<p>C9</p>
