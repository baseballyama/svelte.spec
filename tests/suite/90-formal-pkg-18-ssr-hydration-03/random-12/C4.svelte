<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	void p.sleep(5946).then(() => {
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	}).catch(() => {});
	void p.sleep(3444).then(() => {
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	}).catch(() => {});
</script>

<p>C4</p>
