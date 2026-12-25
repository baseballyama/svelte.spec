<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C13 from './C13.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	import { p } from './p.js';
	void p.sleep(9719).then(() => {
		p.call(hydratable, "l", {"label":"f1039","throws":"t0"}, false);
	}).catch(() => {});
	p.call(hydratable, "m", {"label":"f1040","value":{"count":true}}, true);
	p.call(hydratable, "l", {"label":"f1041","value":{"promise":670050,"value":{"arr":["v0"]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C4</p>
<C5 {ready} />
<C6 {ready} />
<C8 {ready} />
<C13 {ready} />
<C18 {ready} />
<C19 {ready} />
