<script>
	import Child from './Child.svelte';
	const plain = { instance: null, x: 'a' };
</script>

<Child bind:this={plain.instance} />
<Child bind:x={plain.x} />
