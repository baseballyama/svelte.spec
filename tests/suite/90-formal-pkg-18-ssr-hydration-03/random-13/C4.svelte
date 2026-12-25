<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C5 from './C5.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2866","value":{"bad":true}}, true);
	p.sync(() => render(C10).body);
	p.call(hydratable, "k", {"label":"f2872","value":"v1"}, true);
	p.call(hydratable, "l", {"label":"f2873","value":{"promise":738876,"value":{"arr":[{"count":true}]}}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C4</p>
<C5 {ready} />
<C9 {ready} />
