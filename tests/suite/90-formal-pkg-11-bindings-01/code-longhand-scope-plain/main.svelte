<script>
	import Child from './Child.svelte';
	let plain = 'p';
</script>

<Child bind:plain={plain} />
