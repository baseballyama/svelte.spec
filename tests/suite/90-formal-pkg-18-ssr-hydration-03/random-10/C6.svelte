<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(799415);
	p.call(hydratable, "m", {"label":"f2452","value":{"obj":[["a",{"num":"0"}]]}}, true);
	p.call(hydratable, "l", {"label":"f2453","value":{"arr":[{"count":true},{"arr":[{"count":true},{"num":"0"}]}]}}, true);
	p.call(hydratable, "l", {"label":"f2454","value":{"count":true}}, true);
</script>

<p>C6</p>
