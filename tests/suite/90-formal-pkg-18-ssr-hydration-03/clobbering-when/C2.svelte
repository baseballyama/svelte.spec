<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import { p } from './p.js';
	p.call(hydratable, "k", {"label":"f148","throws":"t"}, true);
	p.call(hydratable, "k", {"label":"f149","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f150","value":"a"}, true);
	p.call(hydratable, "k", {"label":"f151","throws":"t"}, true);
	p.call(hydratable, "k", {"label":"f152","value":{"bad":true}}, true);
	p.call(hydratable, "k", {"label":"f153","value":"a"}, true);
</script>

<p>C2</p>
