<script>
	import Child from './Child.svelte';

	let child = $state();
</script>

<Child bind:this={child} />
<button
	onclick={() => {
		console.log(child.f());
		child.change();
		console.log(child.f());
	}}>go</button>
