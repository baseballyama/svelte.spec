<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","throws":"t2"}, true);
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"","throws":"t1"}, true);
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	};
	p.fns.h();
	await p.sleep(665437);
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"","value":"v0"}, true);
		p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
		p.call(hydratable, "l", {"label":"","value":{"promise":706812,"value":{"arr":[{"promise":972777,"value":{"arr":[{"num":"0"}]}}]}}}, true);
		p.call(hydratable, "l", {"label":"","value":{"num":"1"}}, true);
		p.call(hydratable, "m", {"label":"","value":{"arr":[{"promise":367069,"value":{"arr":[{"num":"1"}]}},"v1"]}}, true);
	};
	p.fns.g();
	p.call(hydratable, "k", {"label":"","throws":"t1"}, true);
</script>

<p>C8</p>
