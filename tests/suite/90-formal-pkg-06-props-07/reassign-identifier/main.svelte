<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let child;
	const steps = [
		() => { child.act(); },
		() => { child.act(); },
		() => { n = 2; },
		() => { n = 3; },
		() => { child.act(); }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child n={n} x="old" bind:this={child} />
