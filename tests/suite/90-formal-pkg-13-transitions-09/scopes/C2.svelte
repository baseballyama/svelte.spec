<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e144{path}]<div data-l="e144{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
<svelte:element this={[null, 'section', 'article', 'main'][g.v1[0] ?? 0]} data-l="e146{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e146{path}]
	<svelte:boundary>
		[e145{path}]<div data-l="e145{path}" out:t={{ i: 0, dur: 96 }} data-d="96" onintrostart={g.start} onoutrostart={g.start}></div>
	</svelte:boundary>
</svelte:element>
