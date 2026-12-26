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
	const slow = () => ({ duration: 100 });
	const steps = [
		() => { k = 2; },
		() => { x = 11; },
		() => { k = 3; },
		() => { k = 4; },
	];
	let step = 0;
</script>

<output>{#key check('k', k)}<b out:slow>{k}</b><A value={k} {k} {x} {y} />{/key}{#key check('k2', k)}<s>{k}</s><D value={k} {k} {x} {y} />{/key}</output>
<button onclick={() => steps[step++]()}>next</button>
