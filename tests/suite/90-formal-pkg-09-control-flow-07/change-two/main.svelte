<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import E from './E.svelte';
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
		() => { x = 11; },
		() => { k = 1; x = 12; },
		() => { k = 3; x = 10; },
		() => { y = 21; },
	];
	let step = 0;
</script>

<output>{#key check('k1', k)}<A value={k} {k} {x} {y} />{/key}{#if check('x', (x > 10))}<B value={x} {x} {y} />{:else}<E value={x} {x} {y} />{/if}{#key check('k2', (k + x))}<D value={k} {k} {x} {y} />{/key}</output>
<button onclick={() => steps[step++]()}>next</button>
