<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(8934).then(() => {
		p.call(hydratable, "m", {"label":"f1147","value":"v0"}, true);
	}).catch(() => {});
	p.call(hydratable, "l", {"label":"f1148","throws":"t2"}, true);
	p.call(hydratable, "l", {"label":"f1149","value":{"num":"0"}}, true);
	p.call(hydratable, "m", {"label":"f1150","value":{"num":"1"}}, true);
</script>

<p>C3</p>
