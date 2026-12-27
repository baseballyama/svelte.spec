<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act8 = action('act8');
	let s = $state('S3');
	onMount(() => {
		log('mount5 mount');
		return () => log('mount5 unmount');
	});
	$effect(() => {
		const value = w;
		log('user6', value);
		return () => log('user6 off', value);
	});
	$effect.pre(() => {
		const value = w;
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
{a}<i title={((b ?? '') + (a ?? ''))} use:act8={w} {@attach attachment('att9', ((b ?? '') + (a ?? '')))}>{#if w}{((s ?? '') + (w ?? ''))}<i></i>{/if}{w}</i>
