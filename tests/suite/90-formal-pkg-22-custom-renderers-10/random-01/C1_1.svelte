<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S1');
	onMount(() => {
		log('mount0 mount');
		return () => log('mount0 unmount');
	});
	$effect(() => {
		const value = ((a ?? '') + ('c' ?? ''));
		log('user1', value);
		return () => log('user1 off', value);
	});
	onDestroy(() => log('gone2 gone'));
	onDestroy(() => log('gone3 gone'));
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{s}{s}
