<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1157","value":{"promise":788831,"value":{"arr":[{"count":true}]}}}, true);
	void (async () => {
		p.call(hydratable, "l", {"label":"f1158","value":"v0"}, true);
	})().catch(() => {});
</script>

<p>C6</p>
