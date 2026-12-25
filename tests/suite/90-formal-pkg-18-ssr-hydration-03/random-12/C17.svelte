<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C18 from './C18.svelte';
	import { p } from './p.js';
	await p.sleep(644242);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"","value":{"promise":997869,"value":{"arr":[{"promise":980545,"value":{"arr":["v1"]}}]}}}, true);
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "m", {"label":"","value":"v0"}, true);
	};
	p.fns.h();
	p.call(hydratable, "l", {"label":"","value":"v1"}, true);
	p.sync(() => render(C18).body);
	p.call(hydratable, "k", {"label":"","value":"v0"}, true);
</script>

<p>C17</p>
