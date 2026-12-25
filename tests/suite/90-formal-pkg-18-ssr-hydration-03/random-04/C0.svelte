<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	await p.sleep(296824);
	void p.sleep(5176).then(() => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	}).catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
