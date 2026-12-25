<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "a", {"label":"f43","value":"x"}, false);
	p.call(hydratable, "b", {"label":"f44","value":"x"}, true);
</script>

<p>C0</p>
