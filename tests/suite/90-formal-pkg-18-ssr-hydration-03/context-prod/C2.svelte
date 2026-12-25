<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "g", {"label":"f14","value":"from g"}, true);
	};
	p.call(hydratable, "d", {"label":"f15","value":"x"}, true);
	await p.sleep(20);
	p.fns.g();
	p.fns.h = () => {
		p.call(hydratable, "h", {"label":"f16","value":"from h"}, true);
	};
</script>

<p>C2</p>
