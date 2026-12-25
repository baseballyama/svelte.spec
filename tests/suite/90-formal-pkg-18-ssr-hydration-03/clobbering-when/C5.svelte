<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f160","value":"a"}, true);
	p.fns.g = () => {
		p.call(hydratable, "k", {"label":"f161","value":"b"}, false);
	};
	await p.sleep(1);
	p.fns.g();
	await p.sleep(1);
	p.call(hydratable, "x", {"label":"f162","value":"still runs"}, true);
</script>

<p>C5</p>
