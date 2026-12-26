<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D4 = $derived([null, C2, C3][g.v5[0] ?? 0]);
	const D12 = $derived([null, C7, C9][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<div data-l="e199{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
		<C1 {g} path="{path}" />
		<svelte:boundary>
			<div data-l="e198{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:boundary>
	</div>
	{#key g.v2[0]}
		{#if g.v0[0] === 1}
			<div data-l="e201{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e202{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e200{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
	{/key}
{/if}
{#key g.v2[0]}
	<D4 {g} path="{path}" />
	{#if g.v1[0] === 1}
		<div data-l="e207{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e208{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e206{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
{/key}
{#snippet s5()}
	{#key g.v2[0]}
		<div data-l="e209{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/key}
{/snippet}
{#snippet s6()}
	<D12 {g} path="{path}" />
{/snippet}
{@render [null, s5, s6][g.v4[0] ?? 0]?.()}
