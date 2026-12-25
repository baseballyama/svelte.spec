<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1062","value":{"arr":["v1",{"num":"1"}]}}, true);
	p.call(hydratable, "l", {"label":"f1063","value":"v0"}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1064","value":{"arr":[{"obj":[["a",{"count":true}]]},{"promise":728571,"value":{"arr":[{"count":true}]}}]}}, true);
	})().catch(() => {});
</script>

<p>C9</p>
