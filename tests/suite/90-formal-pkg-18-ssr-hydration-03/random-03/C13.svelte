<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1067","value":{"bad":true}}, true);
	p.sync(() => render(C17).body);
	p.call(hydratable, "k", {"label":"f1071","value":{"arr":[{"promise":96765,"value":{"arr":["v0"]}},"v0"]}}, true);
	p.call(hydratable, "k", {"label":"f1072","value":{"num":"0"}}, true);
	p.call(hydratable, "k", {"label":"f1073","value":{"promise":205613,"value":{"arr":["v1"]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C13</p>
<C14 {ready} />
<C15 {ready} />
<C16 {ready} />
