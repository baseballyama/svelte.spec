<script>
	import { f, handler, log, source, str } from './lib.svelte.js';
	import C4 from './C4.svelte';
	let { up, ev } = $props();
</script>

{#snippet s9(error)}attr9 {str(error)}{/snippet}<svelte:boundary onerror={null} failed={''} pending={'junk'}>{#snippet failed(error)}failed9 {str(error)}{/snippet}{#snippet s10(error)}attr10 {str(error)}{/snippet}<svelte:boundary failed={undefined}><button data-code onclick={() => log(f('f11', {}, () => source.c, () => source.a))}>{#if true}{f('f12', { boom: [0, '1', 'f12!'] }, () => source.a)}{/if}</button></svelte:boundary><button data-code onclick={() => log(f('f13', {}, () => source.a))}>{#if true}{f('f14', { boom: [0, '2', 'f14!'] }, () => source.c)}{/if}</button></svelte:boundary>{#if f('f15', { is: '0' }, () => source.b)}{#if true}{f('f16', {}, () => source.c)}{/if}{#if f('f17', { boom: [0, '2', 'f17!'], is: '1' }, () => source.a, () => source.a)}<C4 ev={ev} />{:else}<svelte:boundary onerror={handler('h21')}></svelte:boundary>{/if}{/if}
