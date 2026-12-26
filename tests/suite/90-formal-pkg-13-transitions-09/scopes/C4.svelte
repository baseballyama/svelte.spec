<script>
	import { t } from './trace.svelte.js';

	let { g, path } = $props();
</script>

[e147{path}]<div data-l="e147{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{#if g.v1[0] === 1}
	[e148{path}]<div data-l="e148{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e149{path}]<div data-l="e149{path}" out:t|global={{ i: 0, dur: 160 }} data-d="160" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
