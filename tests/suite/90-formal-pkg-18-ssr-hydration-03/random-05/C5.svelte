<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1151","value":"v0"}, true);
	await p.sleep(448494);
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f1152","value":"v1"}, true);
		p.call(hydratable, "l", {"label":"f1153","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f1154","value":{"count":true}}, true);
		p.call(hydratable, "k", {"label":"f1155","value":{"count":true}}, true);
	};
	p.fns.h();
	void (async () => {
		p.call(hydratable, "l", {"label":"f1156","throws":"t2"}, true);
	})().catch(() => {});
</script>

<p>C5</p>
