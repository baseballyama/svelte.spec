<script>
	import Child from './Child.svelte';
	let v;
</script>

<Child bind:value={v} />
<p>{v}</p>
