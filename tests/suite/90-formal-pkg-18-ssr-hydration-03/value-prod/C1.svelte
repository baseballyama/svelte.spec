<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "child", {"label":"f9","throws":"c"}, true);
	await p.sleep(1);
	p.call(hydratable, "child", {"label":"f10","value":{"count":true}}, true);
</script>

<p>C1</p>
