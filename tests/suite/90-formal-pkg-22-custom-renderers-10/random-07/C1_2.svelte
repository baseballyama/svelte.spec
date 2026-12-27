<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import C2_2 from './C2_2.svelte';
	import C3_2 from './C3_2.svelte';
	import C4_2 from './C4_2.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S1');
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={a} {@attach attachment('att1', ((s ?? '') + (s ?? '')))}><C2_2 a={s} bind:w={w}><s>{w}</s>{b}</C2_2><C3_2 a={s} b={((w ?? '') + ('c' ?? ''))} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} /></div><C4_2 a={((b ?? '') + ('c' ?? ''))} bind:w={w} />
