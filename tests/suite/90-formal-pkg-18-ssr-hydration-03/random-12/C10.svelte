<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import { p } from './p.js';
	await p.sleep(348);
	await p.sleep(478420);
	await p.sleep(39392);
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"","throws":"t2"}, true);
	};
	p.fns.g();
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C10</p>
<C11 {ready} />
<C12 {ready} />
