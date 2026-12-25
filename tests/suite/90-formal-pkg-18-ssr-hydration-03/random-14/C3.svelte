<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	void p.sleep(5108).then(() => {
		p.call(hydratable, "m", {"label":"f2955","value":"v0"}, true);
	}).catch(() => {});
	await p.sleep(955093);
</script>

<p>C3</p>
