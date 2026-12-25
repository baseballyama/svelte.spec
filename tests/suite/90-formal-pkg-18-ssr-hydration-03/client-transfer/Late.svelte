<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	let on_client = false;
	$effect.root(() => {
		on_client = true;
	})();
	if (!on_client) {
		await p.sleep(5);
		p.call(hydratable, "late", {"label":"f3271","value":"late child"}, true);
		p.call(hydratable, "k", {"label":"f3272","value":"main"}, true);
	}
</script>

<i>l</i>
