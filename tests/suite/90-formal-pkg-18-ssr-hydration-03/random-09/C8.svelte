<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(177645);
	void (async () => {
		p.call(hydratable, "l", {"label":"f2244","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"f2245","value":{"promise":47251,"value":{"arr":[{"promise":267881,"value":{"arr":[{"num":"1"}]}}]}}}, true);
		p.call(hydratable, "k", {"label":"f2246","value":{"obj":[["a","v0"]]}}, true);
		p.call(hydratable, "m", {"label":"f2247","value":{"arr":[{"num":"0"},{"promise":590389,"value":{"arr":[{"num":"0"}]}}]}}, true);
		await p.sleep(3193);
		p.call(hydratable, "m", {"label":"f2248","value":{"promise":114327,"value":{"arr":[{"count":true}]}}}, false);
	})().catch(() => {});
	await p.sleep(611068);
</script>

<p>C8</p>
