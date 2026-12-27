<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import C2_0 from './C2_0.svelte';
	import C3_0 from './C3_0.svelte';
	import C4_0 from './C4_0.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S1');
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={a} {@attach attachment('att1', ((s ?? '') + (s ?? '')))}><C2_0 a={s} bind:w={w}><s>{w}</s>{b}</C2_0><C3_0 a={s} b={((w ?? '') + ('c' ?? ''))} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} /></div><C4_0 a={((b ?? '') + ('c' ?? ''))} bind:w={w} />
