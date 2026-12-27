<script>
	import Child from './Child.svelte';

	let v = $state();
</script>

<p>{v}</p><Child bind:x={() => v, (n) => (v = n)} /><p>{v}</p>
