<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
		p.call(hydratable, "k", {"label":"","value":{"bad":true}}, true);
	};
	p.fns.h();
	await p.sleep(621758);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C4</p>
<C5 {ready} />
<C6 {ready} />
