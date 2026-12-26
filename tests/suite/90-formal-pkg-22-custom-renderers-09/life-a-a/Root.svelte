<svelte:options customRenderer="./a.js" />
<script>
	import { createEventDispatcher } from 'svelte';
	import { cat, log } from './record.js';
	import Child from './Child.svelte';
	import Later from './Later.svelte';
	let { a, b } = $props();
	let n = $state(cat(a, '0'));
	log(cat('init ', cat(a, b)));
	$effect(() => log(cat('n ', n)));
	$effect(() => log(cat('b ', b)));
	export const kind = cat('kind ', a);
	export function more() {
		n = cat(n, '+');
	}
	export function current() {
		return cat(n, b);
	}
	const dispatch = createEventDispatcher();
	export function ping() {
		dispatch('ping', n);
	}
</script>
x{a}<p>{n}{#if b}<Later q={cat(b, n)} />{/if}</p><Child q={n} />
