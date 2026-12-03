<script>
	import Child from './Child.svelte';
	let last = 0;
</script>

<Child on:ping={(e) => (last = e.detail)} />
<p>{last}</p>
