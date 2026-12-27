<script>
	import { f, handler, source } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<svelte:boundary><p>{#if true}{f('t', {}, () => source.a)}{/if}</p>{#snippet pending()}no<C1 />{/snippet}</svelte:boundary>{#snippet s(error)}{#if true}{f('no', { boom: ['no!'] })}{/if}{/snippet}<svelte:boundary pending={s}><C2 /></svelte:boundary><svelte:boundary onerror={handler('h')} pending={'junk'}>{#if true}{f('t2', { boom: [0, '1', 't2!'] }, () => source.a)}{/if}</svelte:boundary>
