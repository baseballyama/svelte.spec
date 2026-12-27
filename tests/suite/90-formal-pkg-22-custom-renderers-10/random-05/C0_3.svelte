<svelte:options runes={true} />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	import C1_3 from './C1_3.svelte';
	import C2_3 from './C2_3.svelte';
	import C5_3 from './C5_3.svelte';
	const act24 = action('act24');
	const act3 = action('act3');
	const act4 = action('act4');
	const act8 = action('act8');
	let s = $state('S0');
	let t = $state('x');
	let ref = $state('');
	onMount(() => {
		log('mount0 mount');
		return () => log('mount0 unmount');
	});
	$effect(() => {
		const value = t;
		log('user1', value);
		return () => log('user1 off', value);
	});
	$effect(() => {
		const value = t;
		log('user2', value);
		return () => log('user2 off', value);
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
<div><div use:act3={((t ?? '') + (s ?? ''))}>{t}</div></div><i title={((s ?? '') + (t ?? ''))} use:act4={s}><C1_3 a={t} b={t} bind:w={s} bind:this={ref} /><i use:act8={((t ?? '') + (t ?? ''))}>{((t ?? '') + (s ?? ''))}<C2_3 a={s} b={t} bind:w={s}><s>{s}</s>{t}</C2_3></i></i>{#if t}<C5_3 a={t} bind:w={s} />{t}{/if}<b title={s} use:act24={((s ?? '') + ('c' ?? ''))} {@attach attachment('att25', ((s ?? '') + ('c' ?? '')))}><div title={((s ?? '') + ('c' ?? ''))}></div></b>
