<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act14 = action('act14');
	const act15 = action('act15');
	let s = $state('S4');
	onMount(() => {
		log('mount13 mount');
		return () => log('mount13 unmount');
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{#if w}<div title={w} use:act14={((s ?? '') + ('c' ?? ''))}>{a}{((a ?? '') + (w ?? ''))}</div>{#if w}{a}{w}{/if}{/if}<b title={((s ?? '') + (s ?? ''))}><div use:act15={b}><div title={w}></div>{w}</div>{s}</b>
