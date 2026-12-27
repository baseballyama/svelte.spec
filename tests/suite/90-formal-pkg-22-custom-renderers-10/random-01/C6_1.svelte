<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S6';
	onMount(() => {
		log('mount19 mount');
		return () => log('mount19 unmount');
	});
	log('log20', ((w ?? '') + (w ?? '')));
	log('log21', b);
	let y = '';
	$: y = a;
	$: log('y22', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{y}<div>{y}</div>
