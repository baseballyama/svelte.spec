<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C13 from './C13.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"promise":948844,"value":{"arr":["v0"]}}}, true);
	p.call(hydratable, "l", {"label":"","value":{"promise":395528,"value":{"arr":[{"num":"1"}]}}}, true);
	await p.sleep(603601);
	void p.sleep(4243).then(() => {
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	}).catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C8</p>
<C9 {ready} />
<C10 {ready} />
<C13 {ready} />
