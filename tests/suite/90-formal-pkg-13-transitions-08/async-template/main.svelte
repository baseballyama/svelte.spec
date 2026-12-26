<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<i>{await g.p0}</i>
<div data-l="e136{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e137{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#if g.v1[0] === 1}
	<div data-l="e138{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e139{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#if g.v2[0] === 1}
	<div data-l="e140{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e141{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#snippet s1()}
	<div data-l="e142{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e143{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{#snippet s2()}
	<div data-l="e144{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e145{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{@render [null, s1, s2][g.v3[0] ?? 0]?.()}
