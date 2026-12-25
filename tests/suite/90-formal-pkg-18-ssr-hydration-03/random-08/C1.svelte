<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import { p } from './p.js';
	await p.sleep(101572);
	p.call(hydratable, "m", {"label":"","value":"v1"}, true);
	void p.sleep(7196).then(() => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, false);
	}).catch(() => {});
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	p.call(hydratable, "m", {"label":"","throws":"t1"}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
