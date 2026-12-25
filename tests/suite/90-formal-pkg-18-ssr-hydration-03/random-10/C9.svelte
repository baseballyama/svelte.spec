<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C10 from './C10.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f2465","value":{"promise":15501,"value":{"arr":[{"promise":984238,"value":{"arr":["v0"]}}]}}}, true);
	await p.sleep(308484);
	await p.sleep(643547);
	p.sync(() => render(C10).body);
</script>

<p>C9</p>
