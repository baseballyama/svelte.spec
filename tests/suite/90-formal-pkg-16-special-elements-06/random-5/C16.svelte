<script>
	import C17 from './C17.svelte';
	let { s } = $props();
</script>

{#if s.v1}
	<meta name="n77" />
	<meta name="n78" />
{/if}
<svelte:head>
	<C17 {s} />
	<meta name="n82" />
</svelte:head>
{#each [...s.v3] as k (k)}
	<meta name="n79" />
	<meta name="n80" />
{/each}
