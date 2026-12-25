<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C9 from './C9.svelte';
	import { p } from './p.js';
	p.sync(() => render(C9).body);
	p.call(hydratable, "k", {"label":"f198","value":{"bad":true}}, false);
	p.call(hydratable, "m", {"label":"f199","value":{"num":"0"}}, true);
	await p.sleep(346796);
	void (async () => {
		p.call(hydratable, "l", {"label":"f200","value":{"num":"1"}}, false);
		p.call(hydratable, "l", {"label":"f201","value":{"promise":867719,"value":{"arr":[{"obj":[["a","v0"]]}]}}}, false);
		p.call(hydratable, "m", {"label":"f202","throws":"t2"}, false);
		p.call(hydratable, "m", {"label":"f203","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"f204","throws":"t1"}, true);
		await p.sleep(575);
		p.call(hydratable, "m", {"label":"f205","value":{"num":"0"}}, true);
	})().catch(() => {});
</script>

<p>C8</p>
