<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import { p } from './p.js';
	p.start(render(C18));
	await p.sleep(120883);
	void p.sleep(3804).then(() => {
		p.call(hydratable, "m", {"label":"f1189","value":{"count":true}}, true);
	}).catch(() => {});
	await p.sleep(971844);
	p.call(hydratable, "l", {"label":"f1190","value":{"obj":[["a",{"count":true}]]}}, true);
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C16</p>
<C17 {ready} />
