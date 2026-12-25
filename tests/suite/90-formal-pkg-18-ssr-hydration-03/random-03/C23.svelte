<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(9217).then(() => {
		p.call(hydratable, "l", {"label":"f1095","value":{"bad":true}}, true);
	}).catch(() => {});
	p.call(hydratable, "l", {"label":"f1096","throws":"t0"}, true);
</script>

<p>C23</p>
