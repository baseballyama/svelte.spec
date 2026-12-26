<script>
	import C1 from './C1.svelte';
	const s = $state({ v0: 0, v1: 'a', v2: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>main {s.v1}</title>
	{#if s.v0}
		<title>on {s.v1}</title>
	{:else}
		<title>off</title>
	{/if}
</svelte:head>
{#key s.v2}
	<C1 {s} />
{/key}
