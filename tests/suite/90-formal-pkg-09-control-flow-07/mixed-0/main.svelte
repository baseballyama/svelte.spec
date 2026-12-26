<script>
	import C0 from './C0.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C18 from './C18.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	let x = $state(1);
	let y = $state(2);
	let a = $state(0);
	let b = $state(1);
	let c = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { a = 2; },
		() => { c = 1; },
		() => { b = 0; x = 1; },
		() => { c = 1; },
		() => { c = 0; },
		() => { b = 1; },
		() => { y = 3; },
		() => { x = 2; b = 1; },
		() => { y = 1; },
		() => { b = 0; c = 3; },
	];
	let step = 0;
</script>

<output>{#key check('top', b)}<C0 value={a} {x} {y} {a} {b} />{#key check('k2', y)}{#if check('t3.0', ((b && b) || (a > 1)))}<C4 value={b} {x} {b} {c} />{:else if check('t3.1', a)}<s>{y}</s>{/if}<C6 value={b} {x} {a} {b} />{/key}{/key}{#if check('u0', !(b && x))}<C7 value={c} {check} {x} {y} {a} {b} {c} />{:else if check('u1', (!c || !b))}{#if check('t17.0', c)}<C18 value={x} {x} {a} {b} {c} />{/if}{#key check('k19', (x || a))}<C20 value={b} {y} {b} />{/key}{:else}<C21 value={x} {x} {y} {a} {c} />{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
