<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	import C22 from './C22.svelte';
	import C24 from './C24.svelte';
	import { p } from './p.js';
	p.sync(() => render(C24).body);
	p.call(hydratable, "l", {"label":"","throws":"t0"}, true);
	p.call(hydratable, "l", {"label":"","value":{"num":"1"}}, false);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C16</p>
<C17 {ready} />
<C19 {ready} />
<C22 {ready} />
