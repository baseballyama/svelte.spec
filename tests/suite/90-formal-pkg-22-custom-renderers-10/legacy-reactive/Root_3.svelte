<svelte:options runes={false} />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import Child_3 from './Child_3.svelte';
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
<x-side><p slot="side" title={double}>{double} {more}</p></x-side><Child_3 a={more} />
