<script>
	import Child from './Child.svelte';
	let count = $state(1);
</script>

<Child bind:value|once|trim={count} />
<output>{count}</output>
