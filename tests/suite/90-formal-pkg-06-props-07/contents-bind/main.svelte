<script>
	import Child from './Child.svelte';
	let x = $state(1);
	let y = $state(2);
	const steps = [
		() => { x = 4; y = 5; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child bind:value={x} bind:b={y} c="3" />
