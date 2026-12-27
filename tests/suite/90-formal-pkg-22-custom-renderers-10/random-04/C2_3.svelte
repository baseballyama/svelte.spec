<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { action, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act9 = action('act9');
	let s = 'S2';
	onMount(() => {
		log('mount5 mount');
		return () => log('mount5 unmount');
	});
	$: log('re6', a);
	onDestroy(() => log('gone7 gone'));
	let y = '';
	$: y = a;
	$: log('y8', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{w}<i title={b} use:act9={s}><div title={s}><slot>fallback</slot></div>{((a ?? '') + ('c' ?? ''))}</i>
