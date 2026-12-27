<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import C3_1 from './C3_1.svelte';
	import C4_1 from './C4_1.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S2');
	$effect.pre(() => {
		const value = a;
		log('pre6', value);
		return () => log('pre6 off', value);
	});
	onDestroy(() => log('gone7 gone'));
	$effect(() => {
		const value = a;
		log('user8', value);
		return () => log('user8 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C3_1 a={b} b={((a ?? '') + (b ?? ''))} bind:w={w} /><C4_1 a={((s ?? '') + ('c' ?? ''))} bind:w={w} />
