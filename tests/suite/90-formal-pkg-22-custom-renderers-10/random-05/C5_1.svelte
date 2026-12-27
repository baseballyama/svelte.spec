<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import C6_1 from './C6_1.svelte';
	let { a = $bindable('da'), b = $bindable('db'), w = $bindable('dw') } = $props();
	let s = $state('S5');
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{b}<C6_1 a={s} bind:w={w} />
