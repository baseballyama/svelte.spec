<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f163","value":"a"}, true);
	p.call(hydratable, "l", {"label":"f164","value":"b"}, true);
	p.call(hydratable, "l", {"label":"f165","value":"b"}, true);
	p.call(hydratable, "k", {"label":"f166","value":"a"}, true);
</script>

<p>C6</p>
