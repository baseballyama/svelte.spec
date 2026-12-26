<script>
	import A from './A.svelte';
	import B from './B.svelte';
	let k = $state(1);
	let m = $state(1);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { m = 2; },
		() => { k = 2; },
		() => { k = 3; m = 3; },
		() => { x = 0; },
		() => { x = 11; m = 4; },
		() => { k = 4; x = 0; },
	];
	let step = 0;
</script>

<output>{#key check('outer', k)}<b>{m}</b>{#key check('inner', m)}<A value={m} {m} {x} {y} />{#if check('x', x)}<B value={x} {x} {y} />{/if}{/key}{/key}</output>
<button onclick={() => steps[step++]()}>next</button>
