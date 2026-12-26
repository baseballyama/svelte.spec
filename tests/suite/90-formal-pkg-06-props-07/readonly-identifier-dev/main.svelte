<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let x = $state(1);
	let child;
	const steps = [
		() => { child.act(); },
		() => { child.act(); },
		() => { child.act(); },
		() => { child.act(); },
		() => { child.act(); },
		() => { n = 2; x = 2; },
		() => { child.act(); }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<i>{x}</i>
<Child a="1" n={n} bind:x={x} bind:this={child} />
