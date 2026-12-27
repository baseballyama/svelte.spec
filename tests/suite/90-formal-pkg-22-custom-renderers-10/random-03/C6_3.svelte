<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S6');
	onMount(() => {
		log('mount17 mount');
		return () => log('mount17 unmount');
	});
	log('log18', s);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{((s ?? '') + ('c' ?? ''))}{s}
