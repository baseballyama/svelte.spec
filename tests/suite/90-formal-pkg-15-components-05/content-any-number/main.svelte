<script>
	import Many from './Many.svelte';
	let a = $state(1);
	let n = $state([1, 2]);
	let step = 0;
	const steps = [
		() => { a = 2; },
		() => { n = []; },
		() => { a = 3; },
		() => { n = [4, 5, 6]; },
		() => { a = 4; }
	];
</script><output><Many {n}>{a}<b>{a + 1}</b></Many></output><button onclick={() => steps[step++]()}>next</button>