<script>
	import Child from './Child.svelte';
	let count = 0;
	$: doubled = count * 2;
</script>

<Child bind:value={count} />
<p>{doubled}</p>
