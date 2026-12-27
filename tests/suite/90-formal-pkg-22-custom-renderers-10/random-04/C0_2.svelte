<svelte:options runes={true} />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	import C1_2 from './C1_2.svelte';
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
{t}{((t ?? '') + ('c' ?? ''))}<C1_2 a={t} bind:w={s} bind:this={ref} />{t}
