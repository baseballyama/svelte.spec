<script>
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	const s = $state({ v0: 1, v1: 'ab', v2: 0, v3: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
	const D7 = $derived([C5, C6][s.v2]);
</script>

<svelte:head>
	<meta name="main" />
	<title>main</title>
</svelte:head>
<div title="div">
	{#if s.v0}
		<C1 {s} />
		<p title="u"></p>
	{/if}
</div>
{#each [...s.v1] as k (k)}
	<C4 {s} {k} />
{/each}
<D7 {s} />
