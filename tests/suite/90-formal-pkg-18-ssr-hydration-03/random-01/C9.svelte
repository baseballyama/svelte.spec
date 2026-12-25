<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f193","value":{"obj":[["a","v1"]]}}, true);
	p.call(hydratable, "k", {"label":"f194","value":{"promise":835391,"value":{"arr":[{"promise":784070,"value":{"arr":["v1"]}}]}}}, true);
	p.call(hydratable, "m", {"label":"f195","value":"v1"}, false);
	p.call(hydratable, "l", {"label":"f196","value":{"promise":658232,"value":{"arr":["v0"]}}}, false);
	p.call(hydratable, "m", {"label":"f197","value":"v0"}, true);
</script>

<p>C9</p>
