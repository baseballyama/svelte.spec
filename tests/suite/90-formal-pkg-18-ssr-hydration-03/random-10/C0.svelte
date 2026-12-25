<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2432","value":"v1"}, true);
	p.call(hydratable, "k", {"label":"f2433","value":{"num":"0"}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
<C4 {ready} />
