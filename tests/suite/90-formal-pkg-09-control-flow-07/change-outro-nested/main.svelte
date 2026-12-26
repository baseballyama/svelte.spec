<script>
	import A from './A.svelte';
	let k = $state(1);
	let m = $state(1);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const slow = () => ({ duration: 100 });
	const steps = [
		() => { m = 2; },
		() => { k = 2; },
		() => { m = 3; },
		() => { k = 3; },
	];
	let step = 0;
</script>

<output>{#key check('outer', k)}<s>{k}</s>{#key check('inner', m)}<b out:slow>{m}</b><A value={m} {m} {x} {y} />{/key}{/key}</output>
<button onclick={() => steps[step++]()}>next</button>
