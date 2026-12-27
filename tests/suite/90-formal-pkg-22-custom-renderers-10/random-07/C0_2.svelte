<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import C1_2 from './C1_2.svelte';
	import C5_2 from './C5_2.svelte';
	let s = 'S0';
	let t = 'x';
	let ref = '';
	let y = '';
	$: y = ((t ?? '') + ('c' ?? ''));
	$: log('y0', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function toggle() {
		t = '';
	}
	export function untoggle() {
		t = 'x';
	}
	export function child() {
		return ref?.send();
	}
	export function refs() {
		return (ref ? 'y' : 'n');
	}
</script>
<div title={y}><C1_2 a={t} b={t} bind:w={() => ((s ?? '') + ('' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} bind:this={ref} /></div><C5_2 a={t} b={((t ?? '') + ('c' ?? ''))} bind:w={s} />{t}<i title={t}>{y}</i>
