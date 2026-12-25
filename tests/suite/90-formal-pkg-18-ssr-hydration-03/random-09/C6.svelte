<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C7 from './C7.svelte';
	import { p } from './p.js';
	p.sync(() => render(C7).body);
	p.call(hydratable, "k", {"label":"f2242","value":{"arr":[{"count":true},{"count":true}]}}, true);
	p.call(hydratable, "m", {"label":"f2243","value":{"promise":334780,"value":{"arr":[{"arr":["v0",{"count":true}]}]}}}, true);
	await p.sleep(490350);
	await p.sleep(448496);
</script>

<p>C6</p>
