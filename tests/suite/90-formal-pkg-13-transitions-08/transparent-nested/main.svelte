<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D5 = $derived([null, C3, C4][g.v2[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<div data-l="e109{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
		{#snippet s1()}
			<D5 {g} path="{path}" />
		{/snippet}
		{#snippet s2()}
			<div data-l="e107{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e108{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{@render [null, s1, s2][g.v1[0] ?? 0]?.()}
	</div>
{/if}
