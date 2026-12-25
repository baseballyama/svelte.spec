<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f95","value":{"promise":36,"value":"x"}}, true);
	p.fail("no content");
</script>

<p>C10</p>
