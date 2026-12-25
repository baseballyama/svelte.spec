<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f3075","value":{"count":true}}, true);
		p.call(hydratable, "k", {"label":"f3076","value":{"count":true}}, true);
	};
	p.fns.h();
	await p.sleep(581135);
	p.call(hydratable, "k", {"label":"f3077","value":"v0"}, true);
	await p.sleep(563441);
	p.sync(() => render(C7).body);
</script>

<p>C6</p>
