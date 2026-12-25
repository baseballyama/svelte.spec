<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f91","value":{"map":[["m",{"promise":25,"value":"x"}]]}}, true);
	p.call(hydratable, "b", {"label":"f92","value":{"set":[{"promise":26,"value":"x"},{"promise":1,"value":"y"}]}}, true);
	await p.sleep(10);
</script>

<p>C7</p>
