<script>
	import A from './A.svelte';
	let o = [];
	let n = 0;
	let x = 10;
	let y = 20;
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { o = o; },
		() => { n = 1; },
		() => { o = null; },
		() => { n = 2; },
		() => { n = 6; },
		() => { n = 7; },
		() => { n = 0; o = undefined; },
	];
	let step = 0;
</script>

<output>{#key check('k', ((n > -1) && ((n > 5) || o)))}<b>{x}</b><A value={x} {x} {y} />{/key}</output>
<button on:click={() => steps[step++]()}>next</button>
