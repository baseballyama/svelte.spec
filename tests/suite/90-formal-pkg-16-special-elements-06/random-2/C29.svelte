<script>
	import C30 from './C30.svelte';
	let { s } = $props();
</script>

<svelte:head>
	<C30 {s} />
</svelte:head>
{#each [...s.v2] as k (k)}
	<p title="n45"></p>
{/each}
