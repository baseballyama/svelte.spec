<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":{"promise":677284,"value":{"arr":["v1"]}}}, true);
	await p.sleep(272797);
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	};
	p.fns.g();
	void p.sleep(5669).then(() => {
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
	}).catch(() => {});
</script>

<p>C5</p>
