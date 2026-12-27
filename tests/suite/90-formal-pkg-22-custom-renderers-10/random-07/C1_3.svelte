<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import C2_3 from './C2_3.svelte';
	import C3_3 from './C3_3.svelte';
	import C4_3 from './C4_3.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S1');
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={a} {@attach attachment('att1', ((s ?? '') + (s ?? '')))}><C2_3 a={s} bind:w={w}><s>{w}</s>{b}</C2_3><C3_3 a={s} b={((w ?? '') + ('c' ?? ''))} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} /></div><C4_3 a={((b ?? '') + ('c' ?? ''))} bind:w={w} />
