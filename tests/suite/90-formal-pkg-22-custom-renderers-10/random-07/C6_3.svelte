<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S6');
	$effect(() => {
		const value = b;
		log('user20', value);
		return () => log('user20 off', value);
	});
	onDestroy(() => log('gone21 gone'));
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{((a ?? '') + (s ?? ''))}{((w ?? '') + (a ?? ''))}
