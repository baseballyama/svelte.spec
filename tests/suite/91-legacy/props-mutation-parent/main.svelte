<script>
	import Child from './Child.svelte';
	let obj = { n: 0 };
</script>

<Child bind:obj />
<p>{obj.n}</p>
