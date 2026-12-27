<svelte:options runes={false} />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import C2_0 from './C2_0.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S1';
	onDestroy(() => log('gone2 gone'));
	$: log('re3', s);
	$: log('re4', w);
	let y = '';
	$: y = ((a ?? '') + ('c' ?? ''));
	$: log('y5', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<b title={s}>{#if w}{w}<b title={w}></b>{/if}<C2_0 a={b} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} /></b>{a}
