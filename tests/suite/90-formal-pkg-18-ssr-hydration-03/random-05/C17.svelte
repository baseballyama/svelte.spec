<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(294087);
	p.call(hydratable, "m", {"label":"f1191","value":"v1"}, true);
	p.call(hydratable, "k", {"label":"f1192","value":{"promise":540499,"value":{"arr":[{"num":"1"}]}}}, true);
</script>

<p>C17</p>
