<script>
	import { f, handler, never, source, str } from './lib.svelte.js';
</script>

{#snippet s0(error)}outer {str(error)}{/snippet}<svelte:boundary onerror={handler('h0')} failed={s0}>{#snippet s1(error)}attribute{/snippet}<svelte:boundary onerror={handler('h1')} pending={s1}><b>{await never}</b>{#snippet pending()}<p>{#if true}{f('p1', { boom: [0, '1', 'p1!'] }, () => source.a)}{/if}</p>{/snippet}</svelte:boundary></svelte:boundary><svelte:boundary onerror={handler('h2')}><svelte:boundary onerror={handler('h3')} pending={'junk'}>{#snippet failed(error)}<i>own {str(error)}</i>{/snippet}{await never}{#snippet pending()}{#if true}{f('p3', { boom: ['p3!'] })}{/if}{/snippet}</svelte:boundary></svelte:boundary>{#snippet s4(error)}<u>{#if true}{f('p4', {}, () => source.a)}{/if}</u>{/snippet}<svelte:boundary pending={s4}>{await never}</svelte:boundary>
