<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f556","value":{"arr":[{"arr":["v0","v1"]},{"promise":435328,"value":{"arr":[{"num":"0"}]}}]}}, true);
	p.call(hydratable, "l", {"label":"f557","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f558","value":"v1"}, true);
	p.call(hydratable, "l", {"label":"f559","value":{"count":true}}, true);
	void (async () => {
		p.call(hydratable, "m", {"label":"f560","throws":"t1"}, true);
	})().catch(() => {});
</script>

<p>C1</p>
