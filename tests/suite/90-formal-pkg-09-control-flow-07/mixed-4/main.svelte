<script>
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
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
		() => { x = 0; },
		() => { x = 1; c = 1; },
		() => { c = 3; a = 0; },
		() => { y = 0; b = 2; },
		() => { a = 2; c = 0; },
		() => { b = 1; x = 1; },
		() => { x = 0; },
		() => { a = 3; y = 1; },
		() => { c = 3; },
		() => { c = 1; b = 3; },
	];
	let step = 0;
</script>

<output>{#key check('top', (a > 0))}{#key check('k0', x)}<C1 value={x} {x} {y} {a} {b} {c} />{#key check('k4', x)}<C5 value={c} {x} {y} {c} />{/key}{/key}<C6 value={a} {x} {y} {a} />{/key}{#if check('u0', !c)}<b>{b}</b>{:else if check('u1', y)}{#if check('t8.0', b)}<C9 value={a} {a} /><C10 value={b} {x} {y} {b} />{:else if check('t8.1', (x || (y || a)))}<i title={(c > 0)}>{a}</i><C12 value={c} {y} {a} {b} {c} />{:else if check('t8.2', (b > 0))}<C13 value={x} {x} {y} />{/if}{:else}<u title={a}>{y}</u>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
