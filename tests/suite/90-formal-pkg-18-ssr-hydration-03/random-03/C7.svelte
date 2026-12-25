<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1046","value":{"count":true}}, true);
	p.call(hydratable, "m", {"label":"f1047","value":"v0"}, true);
	p.call(hydratable, "l", {"label":"f1048","value":{"promise":917223,"value":{"arr":[{"count":true}]}}}, false);
	p.call(hydratable, "l", {"label":"f1049","value":{"bad":true}}, false);
</script>

<p>C7</p>
