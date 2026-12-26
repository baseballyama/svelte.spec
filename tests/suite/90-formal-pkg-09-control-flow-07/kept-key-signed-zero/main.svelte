<script>
	import C from './C.svelte';
	let a = $state(5);
	let b = $state(0);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { a = -0; },
		() => { a = 3; x = 11; },
		() => { a = -0; y = 21; },
		() => { a = 1; },
		() => { b = 2; },
		() => { a = -0; },
	];
	let step = 0;
</script>

<output>{#key check('k', (a && b))}<b>{x}</b><C value={y} {x} {y} />{/key}</output>
<button onclick={() => steps[step++]()}>next</button>
