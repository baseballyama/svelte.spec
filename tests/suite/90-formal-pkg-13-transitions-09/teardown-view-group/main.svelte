<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#each g.v0 as k1 (k1)}
	[e263{path}.{k1}]<div data-l="e263{path}.{k1}" out:t={{ i: 0, dur: {2:32,3:64}[k1] ?? 128 }} data-d="{{2:32,3:64}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v0)}></div>
	[e264{path}.{k1}]<div data-l="e264{path}.{k1}" {@attach (node) => () => g.teardown(node.dataset.l, g.d1_2)}></div>
{/each}
<hr />
