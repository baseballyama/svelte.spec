<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import { action, attachment } from './record.js';
	import C1_3 from './C1_3.svelte';
	import C3_3 from './C3_3.svelte';
	import C5_3 from './C5_3.svelte';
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
<i title={((s ?? '') + (s ?? ''))} use:act0={s} {@attach attachment('att1', ((s ?? '') + ('c' ?? '')))}><C1_3 a={t} b={t} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} bind:this={ref} /></i>{t}<C3_3 a={t} b={s} bind:w={s}><s>{((s ?? '') + ('c' ?? ''))}</s>{t}</C3_3><C5_3 a={t} bind:w={s} />
