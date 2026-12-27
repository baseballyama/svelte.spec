<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import C1_0 from './C1_0.svelte';
	import C2_0 from './C2_0.svelte';
	import C4_0 from './C4_0.svelte';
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
<C1_0 a={t} bind:w={s} bind:this={ref}><s>{s}</s>{t}</C1_0><C2_0 a={s} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} /><C4_0 a={((t ?? '') + ('c' ?? ''))} b={s} bind:w={s} /><div title={((s ?? '') + (s ?? ''))} {@attach attachment('att17', t)}><i title={t}></i></div>
