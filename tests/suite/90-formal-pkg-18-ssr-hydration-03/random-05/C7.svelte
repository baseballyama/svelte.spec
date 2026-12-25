<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(510158);
	p.call(hydratable, "m", {"label":"f1159","value":"v0"}, true);
	await p.sleep(297790);
	void p.sleep(5861).then(() => {
		p.call(hydratable, "m", {"label":"f1160","value":{"count":true}}, true);
	}).catch(() => {});
	void p.sleep(9356).then(() => {
		p.call(hydratable, "m", {"label":"f1161","throws":"t2"}, true);
	}).catch(() => {});
</script>

<p>C7</p>
