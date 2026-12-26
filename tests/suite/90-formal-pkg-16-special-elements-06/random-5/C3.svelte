<script>
	import C4 from './C4.svelte';
	let { s } = $props();
</script>

<svelte:head>
	<title>n45 {s.v7}</title>
	<C4 {s} />
</svelte:head>
{#key s.v4}
	<meta name="n39" />
	<meta name="n40" />
{/key}
