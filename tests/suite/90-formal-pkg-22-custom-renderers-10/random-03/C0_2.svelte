<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { action, attachment } from './record.js';
	import C1_2 from './C1_2.svelte';
	import C3_2 from './C3_2.svelte';
	import C5_2 from './C5_2.svelte';
	const act0 = action('act0');
	let s = $state('S0');
	let t = $state('x');
	let ref = $state('');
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
<i title={((s ?? '') + (s ?? ''))} use:act0={s} {@attach attachment('att1', ((s ?? '') + ('c' ?? '')))}><C1_2 a={t} b={t} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} bind:this={ref} /></i>{t}<C3_2 a={t} b={s} bind:w={s}><s>{((s ?? '') + ('c' ?? ''))}</s>{t}</C3_2><C5_2 a={t} bind:w={s} />
