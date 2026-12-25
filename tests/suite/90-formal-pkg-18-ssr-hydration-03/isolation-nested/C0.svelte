<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f69","value":"outer"}, true);
	p.fns.g = () => {
		p.call(hydratable, "g", {"label":"f70","value":{"count":true}}, true);
	};
	p.start(render(C1));
	await p.sleep(1);
	p.call(hydratable, "k", {"label":"f74","value":"outer"}, true);
	p.fns.g();
	await p.sleep(9);
	p.call(hydratable, "late", {"label":"f75","value":"mine"}, true);
</script>

<p>C0</p>
