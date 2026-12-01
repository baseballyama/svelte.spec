<script>
	import Child from './Child.svelte';

	let v = $state('a');
</script>

<p>{v}</p>
<Child value={v} />
