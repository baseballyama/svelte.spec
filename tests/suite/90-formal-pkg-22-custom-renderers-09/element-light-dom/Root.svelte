<svelte:options customElement={{ tag: 'pkg-22-09-element-light-dom', shadow: 'none' }} customRenderer="./a.js" />
<script>
	import { cat, log } from './record.js';
	import Child from './Child.svelte';
	import Later from './Later.svelte';
	let { a, b } = $props();
	let n = $state(cat(a, '0'));
	log(cat('init ', cat(a, b)));
	$effect(() => log(cat('n ', n)));
	$effect(() => log(cat('b ', b)));
</script>
x{a}<p>{n}{#if b}<Later q={cat(b, n)} />{/if}</p><Child q={n} />
