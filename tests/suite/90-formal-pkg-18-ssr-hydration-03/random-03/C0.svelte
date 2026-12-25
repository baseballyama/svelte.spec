<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C1 from './C1.svelte';
	import { p } from './p.js';
	p.start(render(C1));
	await p.sleep(562010);
	await p.sleep(456488);
	void (async () => {
		p.call(hydratable, "l", {"label":"f1031","value":{"arr":["v0",{"promise":569078,"value":{"arr":["v0"]}}]}}, true);
		p.call(hydratable, "l", {"label":"f1032","value":{"bad":true}}, true);
		await p.sleep(4045);
		p.call(hydratable, "k", {"label":"f1033","value":{"num":"0"}}, true);
	})().catch(() => {});
	await p.sleep(181308);
</script>

<p>C0</p>
