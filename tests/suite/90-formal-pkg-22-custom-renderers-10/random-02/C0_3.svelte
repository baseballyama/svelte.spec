<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	import C1_3 from './C1_3.svelte';
	import C2_3 from './C2_3.svelte';
	import C5_3 from './C5_3.svelte';
	let s = $state('S0');
	let t = $state('x');
	let ref = $state('');
	onMount(() => {
		log('mount0 mount');
		return () => log('mount0 unmount');
	});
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
<C1_3 a={t} b={((t ?? '') + ('c' ?? ''))} bind:w={() => ((s ?? '') + ('<' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))} bind:this={ref} />{#if t}<b title={((s ?? '') + (t ?? ''))}><C2_3 a={s} bind:w={s} /></b>{/if}{t}<b title={t}><C5_3 a={s} b={((t ?? '') + ('c' ?? ''))} bind:w={() => ((s ?? '') + ('' ?? '')), (v) => (s = ((v ?? '') + ('~' ?? '')))}><s>{s}</s></C5_3></b>
