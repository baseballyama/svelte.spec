<script>
	import { mount, unmount } from 'svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C20 from './C20.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import Other1 from './Other1.svelte';
	import Other2 from './Other2.svelte';
	const s = $state({ v0: 1, v1: 1, v2: 'a', v3: 'ba', v4: 2, v5: 't32', v6: 't37', v7: 't41' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1, Other2][i - 1], { target, props: { s } }),
		unmount
	};
	const D15 = $derived([C13, C14][s.v4]);
	const D19 = $derived([C17, C18][s.v4]);
	const D28 = $derived([C26, C27][s.v4]);
</script>

{#if s.v1}
	{#if s.v0}
		<div title="n0">
			<p title="n1"></p>
			<p title="n2"></p>
		</div>
		{#if s.v1}
			<p title="n3"></p>
		{/if}
	{:else}
		<D15 {s} />
	{/if}
{:else}
	{#if s.v1}
		<C16 {s} />
		{#if s.v1}
			<p title="n14"></p>
			<p title="n15"></p>
		{:else}
			<p title="n16"></p>
		{/if}
	{:else}
		{#if s.v1}
			<p title="n17"></p>
		{:else}
			<p title="n18"></p>
			<p title="n19"></p>
		{/if}
	{/if}
	<div title="n20">
		{#if s.v0}
			<p title="n21"></p>
			<p title="n22"></p>
		{:else}
			<p title="n23"></p>
		{/if}
		<D19 {s} />
	</div>
{/if}
{#if s.v1}
	<C20 {s} />
	<C24 {s} />
{:else}
	{#each [...s.v3] as k (k)}
		<C25 {s} {k} />
	{/each}
{/if}
<svelte:head>
	{#if s.v1}
		<D28 {s} />
		{#each [...s.v3] as k (k)}
			<meta name="n53" />
			<meta name="n54" />
		{/each}
		<title>n60 {s.v5}</title>
	{:else}
		{#if s.v0}
			<meta name="n55" />
			<meta name="n56" />
		{:else}
			<meta name="n57" />
			<meta name="n58" />
		{/if}
		{#each [...s.v2] as k (k)}
			<meta name="n59" />
		{/each}
	{/if}
	<title>n61 {s.v5} {null}</title>
</svelte:head>
{#if s.v0}
	<div title="n44">
		<div title="n45">
			<p title="n46"></p>
		</div>
	</div>
{/if}
