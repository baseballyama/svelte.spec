<script>
	import Child from './Child.svelte';
	let n = $state(1);
	let s = $state({"e":2,"a":3});
	const steps = [
		() => { n = 2; },
		() => { s.h = 8; },
		() => { delete s.a; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<Child z="1" a="2" f={n} {...s} c-d="4" $a="5" />
