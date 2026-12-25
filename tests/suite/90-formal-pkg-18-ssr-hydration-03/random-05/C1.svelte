<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import { p } from './p.js';
	p.call(hydratable, "m", {"label":"f1135","value":{"obj":[["a",{"count":true}]]}}, true);
	void (async () => {
		p.call(hydratable, "k", {"label":"f1136","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f1137","value":{"arr":[{"promise":546520,"value":{"arr":[{"num":"1"}]}},"v1"]}}, true);
		p.call(hydratable, "k", {"label":"f1138","throws":"t0"}, true);
		p.call(hydratable, "l", {"label":"f1139","value":{"promise":349231,"value":{"arr":["v0"]}}}, true);
		await p.sleep(3120);
		p.call(hydratable, "k", {"label":"f1140","value":{"num":"0"}}, true);
	})().catch(() => {});
	p.fns.g = () => {
		p.call(hydratable, "l", {"label":"f1141","value":{"arr":[{"num":"1"},{"promise":54124,"value":{"arr":[{"num":"1"}]}}]}}, true);
		p.call(hydratable, "m", {"label":"f1142","value":{"arr":[{"promise":239503,"value":{"arr":["v0"]}},{"num":"0"}]}}, true);
		p.call(hydratable, "m", {"label":"f1143","value":"v0"}, true);
		p.call(hydratable, "k", {"label":"f1144","value":{"promise":925957,"value":{"arr":["v1"]}}}, true);
	};
	p.fns.g();
	// the children are created after the script has run up to here, since they need this value
	const ready = p.ready();
</script>

<p>C1</p>
<C2 {ready} />
<C3 {ready} />
<C4 {ready} />
<C5 {ready} />
<C6 {ready} />
<C7 {ready} />
<C8 {ready} />
<C9 {ready} />
<C10 {ready} />
<C11 {ready} />
<C12 {ready} />
