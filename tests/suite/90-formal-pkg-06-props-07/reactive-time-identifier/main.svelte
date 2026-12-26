<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let s = $state({});
	let child;
	const steps = [
		() => { n = 2; child.act(); n = 3; child.act(); s.b = 1; child.act(); },
		() => { child.act(); }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child n={n} {...s} bind:this={child} />
