<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const s = $state({ v0: 1, v1: 'x' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>main {s.v1}</title>
	<C1 {s} />
	{#if s.v0}
		<title>block</title>
		<meta name="b" />
	{/if}
	<meta name="m" />
</svelte:head>
{#if s.v0}
{:else}
	<C2 {s} />
{/if}
