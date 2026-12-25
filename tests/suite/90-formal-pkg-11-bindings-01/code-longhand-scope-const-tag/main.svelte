<script>
	import Child from './Child.svelte';
</script>

{#if true}{@const constant = 1}<Child bind:constant={constant} />{/if}
