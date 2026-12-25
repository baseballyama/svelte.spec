<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	await p.sleep(5);
	p.call(hydratable, "k", {"label":"f147","value":"b"}, true);
</script>

<p>C1</p>
