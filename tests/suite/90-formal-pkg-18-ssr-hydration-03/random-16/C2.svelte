<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "k", {"label":"","value":{"arr":["v0",{"promise":337050,"value":{"arr":["v0"]}}]}}, true);
	})().catch(() => {});
	await p.sleep(941649);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"","value":{"bad":true}}, true);
	};
	p.fns.h();
	await p.sleep(767249);
</script>

<p>C2</p>
