<script>
	import Child from './Child.svelte';
	let s = $state({"--x":1});
	const steps = [
		() => { s["--y"] = 3; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child {...s} --y="2" />
