<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import Child_4 from './Child_4.svelte';
	let n = '1';
	$: log('second', double);
	let double = '';
	$: log('third', more);
	$: more = ((double ?? '') + ('!' ?? ''));
	let more = '';
	$: double = ((n ?? '') + (n ?? ''));
	log('script', double);
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
	onDestroy(() => log('root gone'));
</script>
<x-side><p slot="side" title={double}>{double} {more}</p></x-side><Child_4 a={more} />
