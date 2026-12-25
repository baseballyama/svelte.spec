<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "b", {"label":"f52","value":"first b"}, true);
</script>

<p>C4</p>
