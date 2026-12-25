<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "m", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "m", {"label":"","value":{"arr":[{"obj":[["a","v0"]]},{"num":"0"}]}}, true);
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
		await p.sleep(3169);
		p.call(hydratable, "k", {"label":"","value":{"promise":20773,"value":{"arr":["v1"]}}}, true);
	})().catch(() => {});
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"","value":{"promise":533836,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
	};
	p.fns.h();
	void (async () => {
		p.call(hydratable, "m", {"label":"","value":{"promise":239469,"value":{"arr":[{"promise":498702,"value":{"arr":["v0"]}}]}}}, false);
		p.call(hydratable, "k", {"label":"","value":"v1"}, false);
		p.call(hydratable, "k", {"label":"","value":"v0"}, false);
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
		await p.sleep(2714);
		p.call(hydratable, "k", {"label":"","value":{"promise":846426,"value":{"arr":[{"promise":30159,"value":{"arr":[{"num":"0"}]}}]}}}, true);
	})().catch(() => {});
	await p.sleep(630531);
</script>

<p>C2</p>
