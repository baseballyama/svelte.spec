<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"","value":{"arr":[{"promise":850121,"value":{"arr":["v0"]}},{"promise":23434,"value":{"arr":["v1"]}}]}}, true);
	void p.sleep(688).then(() => {
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	}).catch(() => {});
</script>

<p>C3</p>
