<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "m", {"label":"f2961","value":"v0"}, true);
		p.call(hydratable, "m", {"label":"f2962","throws":"t1"}, true);
		p.call(hydratable, "l", {"label":"f2963","throws":"t1"}, true);
	};
	p.fns.h();
	p.call(hydratable, "m", {"label":"f2964","value":{"promise":852884,"value":{"arr":[{"promise":348470,"value":{"arr":[{"count":true}]}}]}}}, true);
</script>

<p>C5</p>
