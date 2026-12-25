<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void (async () => {
		p.call(hydratable, "l", {"label":"f1074","value":{"promise":307948,"value":{"arr":[{"count":true}]}}}, true);
	})().catch(() => {});
	void (async () => {
		p.call(hydratable, "l", {"label":"f1075","value":{"num":"0"}}, true);
	})().catch(() => {});
	p.call(hydratable, "l", {"label":"f1076","throws":"t2"}, true);
</script>

<p>C14</p>
