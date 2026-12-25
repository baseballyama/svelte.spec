<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f3061","value":{"bad":true}}, false);
	p.call(hydratable, "k", {"label":"f3062","value":{"obj":[["a",{"num":"0"}]]}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C0</p>
<C1 {ready} />
<C3 {ready} />
<C6 {ready} />
<C8 {ready} />
