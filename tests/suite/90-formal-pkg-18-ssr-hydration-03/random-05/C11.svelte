<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "l", {"label":"f1170","value":"v0"}, true);
	p.call(hydratable, "k", {"label":"f1171","value":{"promise":957959,"value":{"arr":[{"promise":465402,"value":{"arr":["v0"]}}]}}}, true);
</script>

<p>C11</p>
