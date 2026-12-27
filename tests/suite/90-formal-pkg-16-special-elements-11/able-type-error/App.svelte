<script>
	import { f, handler, source } from './lib.svelte.js';
</script>

<svelte:boundary onerror={handler('around0')}>{#snippet s(error)}no{/snippet}<svelte:boundary onerror={'junk'} failed={undefined}>{#if true}{f('t0', { boom: [0, '1', 't0!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('around1')}>{#snippet s(error)}no{/snippet}<svelte:boundary onerror={null} failed={'junk'}>{#if true}{f('t1', { boom: [0, '1', 't1!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('around2')}>{#snippet s(error)}no{/snippet}<svelte:boundary onerror={false} failed={s}>{#if true}{f('t2', { boom: [0, '1', 't2!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('around3')}>{#snippet s(error)}no{/snippet}<svelte:boundary onerror={handler('own')} failed={'junk'}>{#if true}{f('t3', { boom: [0, '1', 't3!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary>
