<script>
	import Child from './Child.svelte';
</script>

<Child title="">
	{#snippet title()}title{/snippet}
</Child>
