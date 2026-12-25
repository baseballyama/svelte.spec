<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f2229","throws":"t0"}, true);
		p.call(hydratable, "m", {"label":"f2230","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f2231","value":{"promise":999218,"value":{"arr":[{"count":true}]}}}, true);
		p.call(hydratable, "l", {"label":"f2232","value":{"promise":677184,"value":{"arr":[{"promise":495458,"value":{"arr":["v0"]}}]}}}, true);
		p.call(hydratable, "l", {"label":"f2233","value":{"promise":849141,"value":{"arr":["v1"]}}}, true);
	};
	p.fns.g();
	p.call(hydratable, "k", {"label":"f2234","throws":"t1"}, true);
</script>

<p>C3</p>
