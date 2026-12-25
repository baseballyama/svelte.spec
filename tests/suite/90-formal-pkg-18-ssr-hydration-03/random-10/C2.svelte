<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(6167).then(() => {
		p.call(hydratable, "m", {"label":"f2436","throws":"t1"}, true);
	}).catch(() => {});
	await p.sleep(788006);
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f2437","throws":"t2"}, true);
		p.call(hydratable, "k", {"label":"f2438","value":"v0"}, true);
	};
	p.fns.h();
	p.call(hydratable, "l", {"label":"f2439","value":"v1"}, true);
</script>

<p>C2</p>
