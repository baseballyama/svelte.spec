<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { onMount } from 'svelte';
	import { action, log } from './record.js';
	import C3_3 from './C3_3.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act10 = action('act10');
	let s = $state('S2');
	onMount(() => {
		log('mount4 mount');
		return () => log('mount4 unmount');
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C3_3 a={w} b={s} bind:w={w} /><div>{#if a}<div use:act10={b}></div>{/if}{s}</div>
