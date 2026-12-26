<script>
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C11 from './C11.svelte';
	import C17 from './C17.svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	import C24 from './C24.svelte';
	import C26 from './C26.svelte';
	import C29 from './C29.svelte';
	import C34 from './C34.svelte';
	import C35 from './C35.svelte';
	import C40 from './C40.svelte';
	import C41 from './C41.svelte';
	import C42 from './C42.svelte';
	import C44 from './C44.svelte';
	import C45 from './C45.svelte';
	let x = $state(1);
	let y = $state(2);
	let a = $state(0);
	let b = $state(0);
	let c = $state(2);
	const check = (name, value) => {
		console.log(name);
		return value;
	};
	const steps = [
		() => { x = 3; },
		() => { a = 0; },
		() => { a = 1; y = 0; },
		() => { c = 1; },
		() => { y = 2; },
		() => { a = 1; c = 2; },
		() => { a = 3; y = 3; },
		() => { b = 1; a = 0; },
		() => { c = 2; },
		() => { a = 0; b = 3; },
	];
	let step = 0;
</script>

<output>{#key check('top', (x && x))}<b title={b}>{a}</b>{#if check('t1.0', !a)}{#if check('t2.0', x)}<C3 value={a} {y} {a} />{:else if check('t2.1', y)}<b title={(b || a)}>{(c || c)}</b>{:else if check('t2.2', (b > 1))}<b>{(x && a)}</b><C6 value={x} {x} {y} {a} {c} />{:else}<s title={!c}>{(a || b)}</s>{/if}{:else}<C8 value={c} {x} {a} {b} {c} />{/if}{/key}{#if check('u0', (b && (a > 0)))}<b title={b}>{(x > 2)}</b>{#if check('t10.0', x)}<C11 value={x} {x} {y} {a} {b} {c} />{#key check('k14', (c > 2))}<b title={c}>{y}</b>{/key}{:else if check('t10.1', !!b)}{#key check('k16', (b && x))}<C17 value={y} {y} />{/key}{:else if check('t10.2', !x)}{#key check('k18', y)}<C19 value={a} {x} {y} {a} {b} {c} /><C20 value={y} {y} {c} />{/key}{:else}{#if check('t21.0', (x > 0))}<b title={(c || a)}>{y}</b><u title={x}>{c}</u>{:else if check('t21.1', (a || (b > 1)))}<C24 value={x} {x} {b} /><b title={(y && a)}>{(y > 1)}</b>{:else}<C26 value={x} {x} {b} {c} />{/if}{#if check('t27.0', b)}<b title={a}>{c}</b><C29 value={c} {a} {c} />{:else if check('t27.1', (a && b))}<s>{x}</s>{:else if check('t27.2', (b > 2))}<u title={a}>{(c || a)}</u><s title={y}>{b}</s>{/if}{/if}{:else if check('u1', (x > 0))}{#if check('t33.0', x)}<C34 value={b} {b} {c} /><C35 value={y} {x} {y} {b} />{:else}<i title={x}>{b}</i><u title={(b > 1)}>{(x || x)}</u>{/if}{#if check('t38.0', ((c && a) || x))}<b title={(a && a)}>{(y || a)}</b><C40 value={a} {a} {b} {c} />{:else}<C41 value={x} {x} {a} {b} {c} /><C42 value={y} {y} />{/if}{:else}{#if check('t43.0', y)}<C44 value={y} {y} {a} />{:else}<C45 value={c} {a} {c} />{#key check('k46', (a || x))}<b title={(c && c)}>{!x}</b><b title={(b || a)}>{(y || a)}</b>{/key}{/if}<u title={(c || a)}>{y}</u>{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
