<svelte:options runes={true} customRenderer="./z.js" />
<script>
	import C1_2 from './C1_2.svelte';
	import C2_2 from './C2_2.svelte';
	import C4_2 from './C4_2.svelte';
	import C5_2 from './C5_2.svelte';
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
<C1_2 a={t} b={s} bind:w={s} bind:this={ref} /><C2_2 a={t} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} /><C4_2 a={((s ?? '') + (t ?? ''))} bind:w={() => ((s ?? '') + ('' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))}><s>{s}</s>{t}</C4_2><b>{((t ?? '') + ('c' ?? ''))}<C5_2 a={t} bind:w={s} /></b>
