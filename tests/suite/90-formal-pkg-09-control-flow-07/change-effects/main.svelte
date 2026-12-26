<script>
	import A from './A.svelte';
	import D from './D.svelte';
	let k = $state(1);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { k = 2; },
		() => { x = 11; k = 3; },
		() => { y = 21; },
		() => { k = 'a'; y = 22; },
	];
	let step = 0;
</script>

<output>{#key check('k', k)}<b>{x}</b><A value={k} {k} {x} {y} /><D value={x} {x} {y} />{/key}<s>{y}</s></output>
<button onclick={() => steps[step++]()}>next</button>
