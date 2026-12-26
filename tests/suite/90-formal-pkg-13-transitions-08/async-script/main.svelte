<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };

	await g.p0;
</script>

<div data-l="e126{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e127{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#if g.v1[0] === 1}
	<div data-l="e128{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e129{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#if g.v2[0] === 1}
	<div data-l="e130{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e131{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#snippet s1()}
	<div data-l="e132{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e133{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{#snippet s2()}
	<div data-l="e134{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e135{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{@render [null, s1, s2][g.v3[0] ?? 0]?.()}
