<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import C1_1 from './C1_1.svelte';
	import C2_1 from './C2_1.svelte';
	import C4_1 from './C4_1.svelte';
	import C5_1 from './C5_1.svelte';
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
<C1_1 a={t} b={s} bind:w={s} bind:this={ref} /><C2_1 a={t} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} /><C4_1 a={((s ?? '') + (t ?? ''))} bind:w={() => ((s ?? '') + ('' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))}><s>{s}</s>{t}</C4_1><b>{((t ?? '') + ('c' ?? ''))}<C5_1 a={t} bind:w={s} /></b>
