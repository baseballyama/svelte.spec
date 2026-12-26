<script>
	import { mount, unmount } from 'svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import Other1 from './Other1.svelte';
	import Other2 from './Other2.svelte';
	const s = $state({ v0: 1, v1: 0, v2: 'bd', v3: 'ab', v4: 2, v5: null, v6: undefined, v7: 't25' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1, Other2][i - 1], { target, props: { s } }),
		unmount
	};
</script>

{#each [...s.v3] as k (k)}
	{#if s.v1}
		{#if s.v1}
			<p title="n0"></p>
			<p title="n1"></p>
		{:else}
			<p title="n2"></p>
			<p title="n3"></p>
		{/if}
		<C5 {s} {k} />
	{:else}
		{#each [...s.v2] as k (k)}
			<p title="n8"></p>
			<p title="n9"></p>
		{/each}
	{/if}
{/each}
{#each [...s.v2] as k (k)}
	{#each [...s.v3] as k (k)}
		<div title="n10">
			<p title="n11"></p>
			<p title="n12"></p>
		</div>
		<div title="n13">
			<p title="n14"></p>
			<p title="n15"></p>
		</div>
	{/each}
	<C6 {s} {k} />
{/each}
<svelte:head>
	{#each [...s.v3] as k (k)}
		<C7 {s} {k} />
		{#each [...s.v2] as k (k)}
			<meta name="n32" />
			<meta name="n33" />
		{/each}
		<title>n35 {s.v0 ? k : s.v7} {s.v5}</title>
	{/each}
	{#key s.v4}
		<meta name="n34" />
		<title>n36 {s.v1 ? s.v6 : s.v5}</title>
	{/key}
</svelte:head>
{#each [...s.v3] as k (k)}
	{#if s.v0}
		<C8 {s} {k} />
	{/if}
{/each}
