<script>
	import Middle from './Middle.svelte';
	let value = $state();
</script>

<p>{value}</p>
{#if true}
	<Middle bind:value />
{/if}
