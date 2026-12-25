<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import { p } from './p.js';
	p.sync(() => render(C8).body);
	void p.sleep(9319).then(() => {
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	}).catch(() => {});
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
<C4 {ready} />
<C5 {ready} />
<C6 {ready} />
<C7 {ready} />
