<script>
	import Child from './Child.svelte';

	let value = $state('a');
	let child;
</script>

<button
	onclick={() => {
		value = 'b';
		console.log(child.read());
	}}>change</button
>
<Child bind:this={child} {value} />
