<script>
	import Child from './Child.svelte';
	let s = $state([1, 2]);
	const steps = [
		() => { s[2] = 3; },
		() => { s[0] = 4; },
		() => { s.length = 1; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...s} />
