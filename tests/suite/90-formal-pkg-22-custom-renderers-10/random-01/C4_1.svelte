<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act15 = action('act15');
	let s = 'S4';
	onMount(() => {
		log('mount11 mount');
		return () => log('mount11 unmount');
	});
	$: log('re12', ((w ?? '') + (s ?? '')));
	log('log13', ((a ?? '') + ('c' ?? '')));
	let y = '';
	$: y = ((s ?? '') + (w ?? ''));
	$: log('y14', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{#if w}{y}{/if}<b use:act15={((a ?? '') + ('c' ?? ''))}><div title={a}>{y}</div>{#if a}<b></b>{/if}</b>
