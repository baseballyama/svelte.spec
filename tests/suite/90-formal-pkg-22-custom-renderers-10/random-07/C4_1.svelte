<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	const act14 = action('act14');
	let s = $state('S4');
	onMount(() => {
		log('mount10 mount');
		return () => log('mount10 unmount');
	});
	$effect.pre(() => {
		const value = w;
		log('pre11', value);
		return () => log('pre11 off', value);
	});
	$effect(() => {
		const value = ((s ?? '') + ('c' ?? ''));
		log('user12', value);
		return () => log('user12 off', value);
	});
	$effect(() => {
		const value = s;
		log('user13', value);
		return () => log('user13 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<b title={((w ?? '') + ('c' ?? ''))}>{#if a}{((w ?? '') + (b ?? ''))}{/if}<div use:act14={a}><b title={w} {@attach attachment('att15', a)}></b></div></b>{a}
