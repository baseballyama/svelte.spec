<script>
	import A from './A.svelte';
	let o = { p: 1 };
	let x = 10;
	let y = 20;
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { o.p = 2; },
		() => { o = o; },
		() => { y = 21; },
		() => { o = { p: 2 }; },
	];
	let step = 0;
</script>

<output>{#key check('k', o)}<u>{o.p}</u><b>{x}</b><A value={x} {x} {y} />{/key}</output>
<button on:click={() => steps[step++]()}>next</button>
