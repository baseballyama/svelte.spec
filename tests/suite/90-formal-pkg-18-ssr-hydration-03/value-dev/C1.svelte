<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "child", {"label":"f29","throws":"c"}, true);
	await p.sleep(1);
	p.call(hydratable, "child", {"label":"f30","value":{"count":true}}, true);
</script>

<p>C1</p>
