<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S2');
	$effect.pre(() => {
		const value = ((b ?? '') + ('c' ?? ''));
		log('pre6', value);
		return () => log('pre6 off', value);
	});
	$effect.pre(() => {
		const value = ((s ?? '') + (b ?? ''));
		log('pre7', value);
		return () => log('pre7 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{#if a}<div title={b}>{((w ?? '') + (a ?? ''))}{w}</div>{((w ?? '') + ('c' ?? ''))}{/if}{((w ?? '') + ('c' ?? ''))}
