<script>
	import Child from './Child.svelte';
</script>

{#await 1 then result}<Child bind:result={result} />{/await}
