<script>
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	let { value, check, x, y, a, b, c } = $props();
	const initial = value;
	console.log('init C7 ' + initial);
	$effect.pre(() => {
		console.log(`run p7 ${initial} ${(b && a)}`);
		return () => console.log(`off p7 ${initial}`);
	});
	$effect(() => {
		console.log(`run e7 ${initial} ${a}`);
		return () => console.log(`off e7 ${initial}`);
	});
	$effect(() => {
		console.log(`run g7 ${initial} ${b}`);
		return () => console.log(`off g7 ${initial}`);
	});
</script>

<C8 value={b} {b} />{#if check('t9.0', a)}<C10 value={b} {a} {b} {c} /><u title={!c}>{x}</u>{:else if check('t9.1', !!b)}<i>{b}</i>{:else if check('t9.2', y)}<b title={(y && x)}>{(c > 0)}</b><C14 value={a} {x} {a} {c} />{:else}<C15 value={y} {x} {y} {a} {c} /><C16 value={b} {x} {y} {b} />{/if}
