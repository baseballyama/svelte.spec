<script>
	import Child from './Child.svelte';
	let count = $state(0);
</script>

<Child on:ping={(e) => (count += e.detail)} />
<p>{count}</p>
