<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f144","value":{"map":[["a",{"promise":5,"value":"x"}]]}}, true);
	p.call(hydratable, "k", {"label":"f145","value":{"map":[["a",{"promise":8,"value":"x"}]]}}, true);
	await p.sleep(100);
</script>

<p>C8</p>
