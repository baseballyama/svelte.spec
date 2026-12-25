<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"","value":{"promise":247642,"value":{"arr":[{"num":"0"}]}}}, true);
	p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	p.call(hydratable, "m", {"label":"","value":"v1"}, true);
</script>

<p>C11</p>
