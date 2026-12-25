<script>
	import Child from './Child.svelte';
	const p = Promise.resolve(1);
	
</script>

<Child x={async function () { return await p; }} />
