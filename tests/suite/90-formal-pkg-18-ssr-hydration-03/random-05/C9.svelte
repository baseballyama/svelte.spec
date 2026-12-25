<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(486387);
	p.call(hydratable, "m", {"label":"f1166","value":{"obj":[["a",{"count":true}]]}}, true);
	await p.sleep(115848);
	p.call(hydratable, "m", {"label":"f1167","value":{"obj":[["a",{"num":"0"}]]}}, true);
</script>

<p>C9</p>
