<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	let x = $state(1);
	let y = $state(2);
	let a = $state(2);
	let b = $state(0);
	let c = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { b = 1; a = 3; },
		() => { b = 2; },
		() => { a = 2; },
		() => { x = 1; c = 0; },
		() => { x = 3; },
		() => { a = 2; },
		() => { y = 2; a = 0; },
		() => { x = 1; },
		() => { y = 0; },
		() => { y = 2; },
	];
	let step = 0;
</script>

<output>{#key check('top', x)}<s title={b}>{c}</s><C1 value={y} {y} />{/key}{#if check('u0', (!y || y))}<C2 value={x} {x} {y} {b} />{:else if check('u1', ((b > 2) || (a && y)))}<C3 value={c} {x} {a} {c} /><C4 value={b} {a} {b} />{:else}<C5 value={c} {y} {b} {c} />{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
