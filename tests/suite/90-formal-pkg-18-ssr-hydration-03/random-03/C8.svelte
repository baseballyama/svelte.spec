<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f1050","throws":"t0"}, true);
	await p.sleep(532751);
	p.call(hydratable, "k", {"label":"f1051","value":{"promise":501773,"value":{"arr":["v0"]}}}, true);
	p.start(render(C11));
	await p.sleep(884377);
	p.start(render(C12));
	await p.sleep(927852);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C8</p>
<C9 {ready} />
<C10 {ready} />
