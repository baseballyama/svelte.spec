<script>
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	const s = $state({ v0: 1, v1: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<meta name="a" />
	<C1 {s} />
	{#if s.v0}
		<C3 {s} />
	{/if}
	<meta name="i" />
</svelte:head>
<div title="t">
	<C4 {s} />
</div>
