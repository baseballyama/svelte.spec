<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#each g.v0 as k1 (k1)}
	[e248{path}.{k1}]<div data-l="e248{path}.{k1}" transition:t={{ i: 0, dur: {2:64,3:32}[k1] ?? 128 }} data-d="{{2:64,3:32}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#each g.v1 as k1 (k1)}
	[e249{path}.{k1}]<div data-l="e249{path}.{k1}" out:t={{ i: 0, dur: {2:64,3:96}[k1] ?? 128 }} data-d="{{2:64,3:96}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start}></div>
	{#if g.v0[0] === 1}{/if}
{/each}
<hr />
