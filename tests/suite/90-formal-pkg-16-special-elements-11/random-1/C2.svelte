<script>
	import { f, log, source, str } from './lib.svelte.js';
	let { up, ev } = $props();
	$effect(() => log(f('f2', {}, () => source.a)));
</script>

{#if f('f3', { is: '1' }, () => source.c)}{#snippet s4(error)}attr4 {str(error)}{/snippet}<svelte:boundary failed={''}>{#if f('f5', { is: '0' }, () => source.c)}{#if true}{f('f6', {}, () => source.b, () => source.a)}{/if}{/if}{#if true}{f('f7', {}, () => source.c)}{/if}</svelte:boundary>{/if}
