<script>
	import C8 from './C8.svelte';
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

<div data-l="e211{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e210{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
</div>
<C8 {g} path="{path}" />
