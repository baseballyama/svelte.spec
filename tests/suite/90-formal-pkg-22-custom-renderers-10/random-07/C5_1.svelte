<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy } from 'svelte';
	import { action, log } from './record.js';
	import C6_1 from './C6_1.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act19 = action('act19');
	let s = $state('S5');
	onDestroy(() => log('gone16 gone'));
	onDestroy(() => log('gone17 gone'));
	$effect.pre(() => {
		const value = a;
		log('pre18', value);
		return () => log('pre18 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<b><b use:act19={((b ?? '') + ('c' ?? ''))}><C6_1 a={b} bind:w={w} /></b></b>{((s ?? '') + ('c' ?? ''))}
