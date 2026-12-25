<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1080","value":{"promise":249132,"value":{"arr":[{"promise":633146,"value":{"arr":["v0"]}}]}}}, true);
	p.call(hydratable, "m", {"label":"f1081","value":{"count":true}}, true);
	p.call(hydratable, "m", {"label":"f1082","value":{"promise":395509,"value":{"arr":[{"promise":834361,"value":{"arr":["v0"]}}]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C19</p>
<C20 {ready} />
<C21 {ready} />
<C22 {ready} />
<C23 {ready} />
