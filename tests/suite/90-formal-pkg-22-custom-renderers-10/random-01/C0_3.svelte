<svelte:options runes={true} />
<script>
	import C1_3 from './C1_3.svelte';
	import C2_3 from './C2_3.svelte';
	import C4_3 from './C4_3.svelte';
	import C5_3 from './C5_3.svelte';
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
<C1_3 a={t} b={s} bind:w={s} bind:this={ref} /><C2_3 a={t} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} /><C4_3 a={((s ?? '') + (t ?? ''))} bind:w={() => ((s ?? '') + ('' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))}><s>{s}</s>{t}</C4_3><b>{((t ?? '') + ('c' ?? ''))}<C5_3 a={t} bind:w={s} /></b>
