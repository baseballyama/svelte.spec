<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import C3_2 from './C3_2.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S2');
	$effect(() => {
		const value = w;
		log('user4', value);
		return () => log('user4 off', value);
	});
	$effect(() => {
		const value = a;
		log('user5', value);
		return () => log('user5 off', value);
	});
	onDestroy(() => log('gone6 gone'));
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C3_2 a={((w ?? '') + (b ?? ''))} bind:w={w}><s>{b}</s></C3_2>{w}
