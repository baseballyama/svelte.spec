<script>
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C13 from './C13.svelte';
	let x = $state(1);
	let y = $state(2);
	let a = $state(1);
	let b = $state(1);
	let c = $state(0);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { y = 1; },
		() => { x = 1; },
		() => { b = 1; },
		() => { c = 0; },
		() => { b = 3; },
		() => { x = 1; },
		() => { c = 3; a = 2; },
		() => { b = 2; },
		() => { a = 1; x = 0; },
		() => { x = 1; },
	];
	let step = 0;
</script>

<output>{#key check('top', x)}<C0 value={c} {x} {a} {b} {c} />{/key}{#if check('u0', b)}<C2 value={y} {y} {b} />{:else if check('u1', !(x && a))}{#if check('t3.0', x)}<u>{b}</u><s title={b}>{(x > 2)}</s>{:else if check('t3.1', ((x > 2) || (b || b)))}<C6 value={b} {x} {b} />{:else}<C7 value={y} {y} {a} {c} />{/if}{:else}{#if check('t8.0', x)}{#if check('t9.0', !(x || a))}<s title={(x > 2)}>{(c || a)}</s>{:else if check('t9.1', x)}<s>{!x}</s>{:else}<i title={y}>{b}</i>{/if}{:else}<C13 value={a} {a} {b} {c} />{/if}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
