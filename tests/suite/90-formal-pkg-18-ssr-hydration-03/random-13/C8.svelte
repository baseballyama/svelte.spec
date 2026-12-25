<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f2887","value":{"num":"0"}}, true);
	p.call(hydratable, "k", {"label":"f2888","value":{"obj":[["a","v0"]]}}, true);
	p.call(hydratable, "k", {"label":"f2889","value":"v0"}, true);
</script>

<p>C8</p>
