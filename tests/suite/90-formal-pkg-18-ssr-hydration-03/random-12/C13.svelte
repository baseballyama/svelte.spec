<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import { p } from './p.js';
	p.fns.h = () => {
		p.call(hydratable, "l", {"label":"","throws":"t2"}, true);
		p.call(hydratable, "m", {"label":"","value":"v1"}, true);
		p.call(hydratable, "m", {"label":"","value":{"num":"0"}}, true);
	};
	p.fns.h();
	p.call(hydratable, "l", {"label":"","throws":"t1"}, true);
	p.call(hydratable, "l", {"label":"","value":{"num":"0"}}, true);
	await p.sleep(233753);
	p.start(render(C15));
	await p.sleep(124828);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C13</p>
<C14 {ready} />
