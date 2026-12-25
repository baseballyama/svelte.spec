<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f1172","value":{"count":true}}, true);
</script>

<p>C12</p>
