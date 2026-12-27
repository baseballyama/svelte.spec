<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S1');
	log('log5', b);
	onMount(() => {
		log('mount6 mount');
		return () => log('mount6 unmount');
	});
	$effect(() => {
		const value = s;
		log('user7', value);
		return () => log('user7 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{#if a}{#if a}{w}{/if}{/if}{w}
