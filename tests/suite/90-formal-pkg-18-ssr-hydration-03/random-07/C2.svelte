<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C3 from './C3.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f1800","value":{"arr":[{"count":true},{"count":true}]}}, true);
	p.sync(() => render(C3).body);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1803","value":{"promise":813598,"value":{"arr":[{"obj":[["a",{"count":true}]]}]}}}, false);
		p.call(hydratable, "m", {"label":"f1804","value":"v1"}, true);
		await p.sleep(4648);
		p.call(hydratable, "m", {"label":"f1805","value":{"count":true}}, true);
	})().catch(() => {});
</script>

<p>C2</p>
