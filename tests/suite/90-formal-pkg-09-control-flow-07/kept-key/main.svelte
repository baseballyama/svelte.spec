<script>
	import C from './C.svelte';
	let n = $state(1);
	let x = $state(10);
	let y = $state(20);
	let z = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { x = 11; },
		() => { y = 21; },
		() => { n = 2; },
		() => { n = 3; x = 12; },
		() => { z = 1; },
		() => { n = 1; x = 13; y = 22; },
	];
	let step = 0;
</script>

<output>{#key check('k', (n > 0))}<b title={y}>{x}</b><u>{(x + n)}</u><C value={y} {x} {y} />{/key}<s>{z}</s></output>
<button onclick={() => steps[step++]()}>next</button>
