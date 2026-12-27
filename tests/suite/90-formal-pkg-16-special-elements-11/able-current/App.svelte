<script>
	import { f, handler, source, str } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<svelte:boundary onerror={handler('around0')}><svelte:boundary onerror={source.b === '0' ? handler('inner0') : null}>{#if true}{f('t0', { boom: [0, '1', 't0!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('outside0')}>{#snippet s0(error)}<i>{str(error)}</i>{/snippet}<svelte:boundary failed={source.b === '0' ? s0 : false}><C1 /></svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('around1')}><svelte:boundary onerror={source.b === '1' ? handler('inner1') : null}>{#if true}{f('t1', { boom: [0, '1', 't1!'] }, () => source.a)}{/if}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('outside1')}>{#snippet s1(error)}<i>{str(error)}</i>{/snippet}<svelte:boundary failed={source.b === '1' ? s1 : false}><C2 /></svelte:boundary></svelte:boundary>
