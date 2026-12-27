<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import C1_1 from './C1_1.svelte';
	import C2_1 from './C2_1.svelte';
	import C4_1 from './C4_1.svelte';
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
<C1_1 a={t} bind:w={s} bind:this={ref}><s>{s}</s>{t}</C1_1><C2_1 a={s} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} /><C4_1 a={((t ?? '') + ('c' ?? ''))} b={s} bind:w={s} /><div title={((s ?? '') + (s ?? ''))} {@attach attachment('att17', t)}><i title={t}></i></div>
