<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1797","value":{"arr":[{"promise":84774,"value":{"arr":["v0"]}},{"num":"1"}]}}, true);
	p.call(hydratable, "l", {"label":"f1798","value":"v1"}, true);
</script>

<p>C0</p>
