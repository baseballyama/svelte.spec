<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f1034","value":{"num":"1"}}, true);
		p.call(hydratable, "k", {"label":"f1035","value":{"count":true}}, true);
		p.call(hydratable, "m", {"label":"f1036","value":{"num":"0"}}, true);
	};
	p.fns.g();
	p.call(hydratable, "k", {"label":"f1037","value":"v0"}, false);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1038","value":"v1"}, true);
	})().catch(() => {});
</script>

<p>C3</p>
