<script>
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C12 from './C12.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	let x = $state(1);
	let y = $state(2);
	let a = $state(1);
	let b = $state(1);
	let c = $state(1);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { y = 3; },
		() => { x = 3; c = 2; },
		() => { a = 1; x = 0; },
		() => { c = 1; },
		() => { a = 1; },
		() => { x = 1; b = 1; },
		() => { c = 2; b = 2; },
		() => { x = 1; y = 2; },
		() => { y = 1; },
		() => { a = 1; },
	];
	let step = 0;
</script>

<output>{#key check('top', b)}{#key check('k0', !c)}{#key check('k1', (x > 0))}<u title={(a || x)}>{a}</u>{/key}<u title={(y || y)}>{c}</u>{/key}{/key}{#if check('u0', (a && !x))}<b>{(c || y)}</b>{:else if check('u1', y)}<C5 value={a} {a} {b} {c} />{:else}{#if check('t6.0', (y > 2))}{#if check('t7.0', a)}<C8 value={c} {x} {y} {c} /><C9 value={b} {a} {b} />{:else if check('t7.1', (b || c))}<b>{(a > 0)}</b>{:else}<i title={!b}>{(a && b)}</i>{/if}<C12 value={b} {a} {b} />{:else if check('t6.1', !c)}{#if check('t13.0', x)}<i>{(x && x)}</i>{:else}<i title={a}>{(y > 2)}</i><i title={a}>{b}</i>{/if}<C17 value={c} {x} {a} {c} />{:else}<C18 value={y} {x} {y} {a} {b} {c} />{/if}{#key check('k21', x)}<u>{(a > 2)}</u>{#if check('t23.0', (b > 0))}<i>{(y > 2)}</i>{:else}<u>{x}</u>{/if}{/key}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
