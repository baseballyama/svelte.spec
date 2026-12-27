<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	import C1_1 from './C1_1.svelte';
	const act7 = action('act7');
	let s = 'S0';
	let t = 'x';
	let ref = '';
	onMount(() => {
		log('mount0 mount');
		return () => log('mount0 unmount');
	});
	$: log('re1', s);
	$: log('re2', t);
	let y = '';
	$: y = t;
	$: log('y3', y);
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
{s}{#if t}{y}{t}{/if}<C1_1 a={s} b={t} bind:w={s} bind:this={ref}><s>{t}</s></C1_1><div title={((t ?? '') + (t ?? ''))} use:act7={t} {@attach attachment('att8', s)}>{y}{t}</div>
