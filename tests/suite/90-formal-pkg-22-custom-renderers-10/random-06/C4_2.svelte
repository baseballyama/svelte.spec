<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, log } from './record.js';
	import C5_2 from './C5_2.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act13 = action('act13');
	let s = $state('S4');
	onMount(() => {
		log('mount10 mount');
		return () => log('mount10 unmount');
	});
	onMount(() => {
		log('mount11 mount');
		return () => log('mount11 unmount');
	});
	$effect(() => {
		const value = b;
		log('user12', value);
		return () => log('user12 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{s}<i title={((b ?? '') + (b ?? ''))} use:act13={((a ?? '') + ('c' ?? ''))}><C5_2 a={b} bind:w={w}><s>{s}</s>{a}</C5_2></i>
