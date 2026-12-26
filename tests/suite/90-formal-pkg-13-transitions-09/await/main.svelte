<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#await g.v0}
	[e271{path}]<div data-l="e271{path}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
{:then}
	[e272{path}]<div data-l="e272{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e273{path}]<div data-l="e273{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{:catch}
	[e274{path}]<div data-l="e274{path}"></div>
{/await}
