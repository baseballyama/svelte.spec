<script>
	import Child from './Child.svelte';
	let n = $state(1);
	const steps = [
		() => { n = 2; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child a={n} />
