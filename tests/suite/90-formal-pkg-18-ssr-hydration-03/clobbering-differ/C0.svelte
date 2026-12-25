<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f96","value":"a"}, true);
	p.call(hydratable, "k", {"label":"f97","value":"b"}, true);
	await p.sleep(100);
</script>

<p>C0</p>
