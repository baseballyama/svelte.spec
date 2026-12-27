<script>
	import { f, handler, source, str } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>

<svelte:boundary onerror={handler('around')}><p>p</p>{#if f('c', { is: '1' }, () => source.a)}<svelte:boundary onerror={handler('inside')}><C1 />{#snippet failed(error)}<i>inside {str(error)}</i>{/snippet}</svelte:boundary><svelte:boundary failed={false}><u>u</u></svelte:boundary>{#if true}{f('t', { boom: [0, '1', 't!'] }, () => source.b)}{/if}{:else}no{/if}</svelte:boundary><svelte:boundary>{#snippet failed(error)}<i>second {str(error)}</i>{/snippet}{#if f('c', { is: '1' }, () => source.a)}<C2 />{/if}</svelte:boundary>
