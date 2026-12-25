<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"f1162","value":{"obj":[["a",{"num":"1"}]]}}, true);
		p.call(hydratable, "k", {"label":"f1163","value":{"bad":true}}, true);
		p.call(hydratable, "l", {"label":"f1164","value":{"promise":655344,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, true);
		p.call(hydratable, "m", {"label":"f1165","value":{"count":true}}, true);
	};
	p.fns.h();
	await p.sleep(186280);
</script>

<p>C8</p>
