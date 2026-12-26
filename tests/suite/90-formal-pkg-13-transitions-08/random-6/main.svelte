<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D5 = $derived([null, C3, C4][g.v5[0] ?? 0]);
	const D11 = $derived([null, C9, C10][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<div data-l="e367{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}>
		{#snippet s1()}
			<div data-l="e364{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{#snippet s2()}
			<div data-l="e365{path}"></div>
			<div data-l="e366{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{@render [null, s1, s2][g.v4[0] ?? 0]?.()}
	</div>
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e371{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e370{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e368{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e369{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
		</div>
	</svelte:element>
{/if}
{#if g.v1[0] === 1}
	{#if g.v0[0] === 1}
		<div data-l="e377{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e376{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	<D5 {g} path="{path}" />
{:else}
	{#key g.v2[0]}
		<div data-l="e372{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e373{path}"></div>
	{/key}
	{#snippet s6()}
		<div data-l="e374{path}"></div>
		<div data-l="e375{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render s6()}
{/if}
{#snippet s7()}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e383{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e382{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</svelte:element>
	<D11 {g} path="{path}" />
{/snippet}
{#snippet s8()}
	{#key g.v2[0]}
		<div data-l="e387{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e386{path}"></div>
		</div>
	{/key}
{/snippet}
{@render [null, s7, s8][g.v4[0] ?? 0]?.()}
