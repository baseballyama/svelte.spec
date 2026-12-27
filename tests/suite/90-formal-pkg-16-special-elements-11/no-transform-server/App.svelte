<script>
	import { f, source, str } from './lib.svelte.js';
</script>

<p><svelte:boundary>{#snippet failed(error)}<i>no {str(error)}</i>{/snippet}{#if true}{f('t', {}, () => source.a)}{/if}</svelte:boundary></p><svelte:boundary>{#if true}{f('t2', { boom: ['t2!'] })}{/if}{#snippet pending()}<b>wait</b>{/snippet}</svelte:boundary>{#snippet s(error)}no{/snippet}<svelte:boundary pending={undefined} failed={s}>{#if true}{f('u', {}, () => source.a)}{/if}</svelte:boundary>
