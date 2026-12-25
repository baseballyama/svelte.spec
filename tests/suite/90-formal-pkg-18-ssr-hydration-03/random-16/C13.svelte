<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C14 from './C14.svelte';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	p.call(hydratable, "m", {"label":"","value":{"num":"1"}}, true);
	p.call(hydratable, "l", {"label":"","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"","value":"v0"}, true);
	p.sync(() => render(C14).body);
</script>

<p>C13</p>
