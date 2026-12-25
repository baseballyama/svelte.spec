<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(5);
	p.call(hydratable, "k", {"label":"f63","value":"B"}, true);
	await p.sleep(10);
	p.call(hydratable, "k", {"label":"f64","value":"B"}, true);
	p.call(hydratable, "l", {"label":"f65","value":"B"}, true);
</script>

<p>C2</p>
