<svelte:options runes={false} />
<script>
	import { onDestroy } from 'svelte';
	import { log } from './record.js';
	import C2_0 from './C2_0.svelte';
	import C3_0 from './C3_0.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S1';
	$: log('re1', b);
	onDestroy(() => log('gone2 gone'));
	onDestroy(() => log('gone3 gone'));
	let y = '';
	$: y = ((w ?? '') + ('c' ?? ''));
	$: log('y4', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C2_0 a={((w ?? '') + (a ?? ''))} bind:w={w}><s>{b}</s>{b}</C2_0><C3_0 a={a} b={w} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} />
