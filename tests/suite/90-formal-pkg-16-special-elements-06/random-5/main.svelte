<script>
	import { mount, unmount } from 'svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	import Other1 from './Other1.svelte';
	import Other2 from './Other2.svelte';
	const s = $state({ v0: 0, v1: 0, v2: 'ab', v3: '', v4: 1, v5: 't41', v6: 't46', v7: 't48' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1, Other2][i - 1], { target, props: { s } }),
		unmount
	};
	const D23 = $derived([C18, C19][s.v4]);
</script>

{#each [...s.v2] as k (k)}
	{#if s.v0}
		{#if s.v1}
			<p title="n0"></p>
		{:else}
			<p title="n1"></p>
		{/if}
	{:else}
		{#if s.v1}
			<p title="n2"></p>
		{:else}
			<p title="n3"></p>
		{/if}
		{#if s.v1}
			<p title="n4"></p>
		{:else}
			<p title="n5"></p>
			<p title="n6"></p>
		{/if}
	{/if}
	{#if s.v0}
		{#if s.v1}
			<p title="n7"></p>
			<p title="n8"></p>
		{:else}
			<p title="n9"></p>
			<p title="n10"></p>
		{/if}
		{#each [...s.v2] as k (k)}
			<p title="n11"></p>
		{/each}
	{:else}
		{#if s.v0}
			<p title="n12"></p>
		{/if}
		{#each [...s.v3] as k (k)}
			<p title="n13"></p>
		{/each}
	{/if}
{/each}
{#if s.v0}
	{#key s.v4}
		{#each [...s.v2] as k (k)}
			<p title="n14"></p>
		{/each}
		{#if s.v1}
			<p title="n15"></p>
			<p title="n16"></p>
		{/if}
	{/key}
{:else}
	{#if s.v1}
		{#key s.v4}
			<p title="n17"></p>
			<p title="n18"></p>
		{/key}
	{/if}
{/if}
{#key s.v4}
	<D23 {s} />
{/key}
