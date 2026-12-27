<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { action, attachment, log } from './record.js';
	import C6_2 from './C6_2.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act19 = action('act19');
	let s = $state('S5');
	$effect(() => {
		const value = ((b ?? '') + ('c' ?? ''));
		log('user15', value);
		return () => log('user15 off', value);
	});
	$effect.pre(() => {
		const value = a;
		log('pre16', value);
		return () => log('pre16 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C6_2 a={((b ?? '') + (w ?? ''))} bind:w={w} /><i title={((a ?? '') + ('c' ?? ''))} use:act19={((a ?? '') + ('c' ?? ''))}><i title={s}>{w}</i><i title={w} {@attach attachment('att20', ((s ?? '') + ('c' ?? '')))}>{s}<b></b></i></i>
