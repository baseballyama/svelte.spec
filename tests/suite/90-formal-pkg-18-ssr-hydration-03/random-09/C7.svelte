<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f2240","value":{"bad":true}}, true);
	p.call(hydratable, "m", {"label":"f2241","value":{"num":"0"}}, false);
</script>

<p>C7</p>
