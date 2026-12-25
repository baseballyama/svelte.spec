<script>
	import Child from './Child.svelte';
</script>

{#if true}{const a = $state('x')}<Child bind:value={a} />{/if}
