<svelte:options runes={true} />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import C3_0 from './C3_0.svelte';
	import C4_0 from './C4_0.svelte';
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
<C3_0 a={b} b={((a ?? '') + (b ?? ''))} bind:w={w} /><C4_0 a={((s ?? '') + ('c' ?? ''))} bind:w={w} />
