<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1068","value":"v0"}, true);
	p.call(hydratable, "m", {"label":"f1069","value":{"arr":[{"count":true},"v0"]}}, true);
	p.call(hydratable, "l", {"label":"f1070","value":{"bad":true}}, true);
</script>

<p>C17</p>
