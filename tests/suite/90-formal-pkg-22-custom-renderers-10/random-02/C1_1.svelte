<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { action, attachment, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act4 = action('act4');
	let s = $state('S1');
	onDestroy(() => log('gone1 gone'));
	onDestroy(() => log('gone2 gone'));
	$effect(() => {
		const value = w;
		log('user3', value);
		return () => log('user3 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={((b ?? '') + (b ?? ''))}>{s}{((a ?? '') + ('c' ?? ''))}</div>{#if a}<div title={s} use:act4={((w ?? '') + (w ?? ''))} {@attach attachment('att5', ((b ?? '') + (b ?? '')))}>{((a ?? '') + ('c' ?? ''))}{((w ?? '') + ('c' ?? ''))}</div>{/if}
