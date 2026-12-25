<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f154","throws":"t"}, true);
	p.call(hydratable, "k", {"label":"f155","value":"a"}, true);
	p.call(hydratable, "k", {"label":"f156","value":"a"}, true);
	p.call(hydratable, "k", {"label":"f157","value":"b"}, true);
</script>

<p>C3</p>
