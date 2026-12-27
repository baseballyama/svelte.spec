<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S3');
	$effect.pre(() => {
		const value = b;
		log('pre7', value);
		return () => log('pre7 off', value);
	});
	$effect(() => {
		const value = ((w ?? '') + ('c' ?? ''));
		log('user8', value);
		return () => log('user8 off', value);
	});
	$effect(() => {
		const value = ((w ?? '') + ('c' ?? ''));
		log('user9', value);
		return () => log('user9 off', value);
	});
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{b}<i>{b}{a}</i>
