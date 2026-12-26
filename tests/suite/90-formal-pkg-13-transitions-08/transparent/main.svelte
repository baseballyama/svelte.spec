<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C18 from './C18.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D5 = $derived([null, C3, C4][g.v2[0] ?? 0]);
	const D11 = $derived([null, C9, C10][g.v6[0] ?? 0]);
	const D17 = $derived([null, C15, C16][g.v9[0] ?? 0]);
</script>

{#snippet s1()}
	<div data-l="e54{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e55{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{#snippet s2()}
	{#if g.v0[0] === 1}
		<div data-l="e56{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e57{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	<div data-l="e58{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e59{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
{@render [null, s1, s2][g.v1[0] ?? 0]?.()}
<D5 {g} path="{path}" />
<svelte:element this={[null, 'section', 'article', 'main'][g.v3[0] ?? 0]} data-l="e69{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e66{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	<C6 {g} path="{path}" />
</svelte:element>
{#if g.v4[0] === 1}
	{#snippet s7()}
		<div data-l="e70{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e71{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s8()}
		{#if g.v0[0] === 1}
			<div data-l="e72{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e73{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
		<div data-l="e74{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e75{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render [null, s7, s8][g.v5[0] ?? 0]?.()}
	<D11 {g} path="{path}" />
	<svelte:element this={[null, 'section', 'article', 'main'][g.v7[0] ?? 0]} data-l="e85{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e82{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<C12 {g} path="{path}" />
	</svelte:element>
{/if}
{#each g.v0 as k1 (k1)}
	{#snippet s13()}
		<div data-l="e86{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e87{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s14()}
		{#if g.v0[0] === 1}
			<div data-l="e88{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e89{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
		<div data-l="e90{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e91{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render [null, s13, s14][g.v8[0] ?? 0]?.()}
	<D17 {g} path="{path}.{k1}" />
	<svelte:element this={[null, 'section', 'article', 'main'][g.v10[0] ?? 0]} data-l="e101{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e98{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<C18 {g} path="{path}.{k1}" />
	</svelte:element>
{/each}
