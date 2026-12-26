<script>
	import D from './D.svelte';
	let n = $state(1);
	let m = $state(1);
	let k = $state(1);
	let x = $state(10);
	let y = $state(20);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { n = 2; },
		() => { n = 3; m = 2; },
		() => { n = 4; m = 0; },
		() => { m = 0; y = 21; },
		() => { n = 5; k = 2; },
		() => { x = 11; n = 6; },
		() => { m = 3; k = 3; y = 22; },
	];
	let step = 0;
</script>

<output>{#if check('n', n)}<b>{x}</b>{#if check('m', m)}<u title={x}>{m}</u>{:else}<i>{y}</i>{/if}{#key check('k', k)}<s>{x}</s><D value={k} {k} {x} {y} />{/key}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
