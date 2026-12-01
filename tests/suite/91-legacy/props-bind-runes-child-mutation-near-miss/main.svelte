<script>
	import Child from './Child.svelte';
	let obj = { n: 0 };
</script>

<Child {obj} />
<p>{obj.n}</p>
