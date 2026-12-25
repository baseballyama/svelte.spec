<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.g = () => {
		p.call(hydratable, "m", {"label":"f1193","value":{"count":true}}, true);
		p.call(hydratable, "m", {"label":"f1194","throws":"t1"}, true);
		p.call(hydratable, "l", {"label":"f1195","value":{"promise":164427,"value":{"arr":["v0"]}}}, true);
		p.call(hydratable, "m", {"label":"f1196","value":{"obj":[["a",{"arr":["v0",{"count":true}]}]]}}, true);
		p.call(hydratable, "m", {"label":"f1197","value":{"count":true}}, true);
	};
	p.fns.g();
	p.fns.h = () => {
		p.call(hydratable, "k", {"label":"f1198","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f1199","value":{"arr":[{"num":"0"},{"num":"0"}]}}, true);
		p.call(hydratable, "k", {"label":"f1200","throws":"t2"}, true);
		p.call(hydratable, "m", {"label":"f1201","value":{"promise":642581,"value":{"arr":[{"promise":47784,"value":{"arr":[{"num":"0"}]}}]}}}, true);
	};
	p.fns.h();
</script>

<p>C19</p>
