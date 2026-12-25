<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f1087","value":{"obj":[["a","v1"]]}}, true);
		p.call(hydratable, "k", {"label":"f1088","value":{"obj":[["a","v1"]]}}, true);
		p.call(hydratable, "k", {"label":"f1089","value":{"num":"0"}}, true);
		p.call(hydratable, "k", {"label":"f1090","value":{"promise":258256,"value":{"arr":["v0"]}}}, true);
	};
	p.fns.h();
	p.call(hydratable, "m", {"label":"f1091","throws":"t2"}, true);
	void p.sleep(5317).then(() => {
		p.call(hydratable, "l", {"label":"f1092","value":"v1"}, true);
	}).catch(() => {});
	await p.sleep(488394);
</script>

<p>C21</p>
