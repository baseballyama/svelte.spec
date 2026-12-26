<script>
	import { mount, unmount } from 'svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C31 from './C31.svelte';
	import Other1 from './Other1.svelte';
	import Other2 from './Other2.svelte';
	const s = $state({ v0: 1, v1: 1, v2: 'dcba', v3: 'cab', v4: 2, v5: null, v6: null, v7: 't34' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value),
		mount: (i, target) => mount([Other1, Other2][i - 1], { target, props: { s } }),
		unmount
	};
	const D9 = $derived([C6, C8][s.v4]);
	const D12 = $derived([C10, C11][s.v4]);
	const D32 = $derived([C29, C31][s.v4]);
</script>

<svelte:head>
	<D9 {s} />
	{#key s.v4}
		<D12 {s} />
	{/key}
</svelte:head>
<C13 {s} />
{#if s.v1}
	<C28 {s} />
	<D32 {s} />
{:else}
	{#if s.v1}
		{#each [...s.v3] as k (k)}
			<p title="n56"></p>
		{/each}
	{/if}
{/if}
