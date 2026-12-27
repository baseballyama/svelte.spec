<script>
	import { f, handler, source, str } from './lib.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
</script>

<C1 /><C3 />{#snippet s22(error)}attr22 {str(error)}{/snippet}<svelte:boundary failed={s22}>{#if true}{f('f23', {}, () => source.c)}{/if}<svelte:boundary onerror={handler('h24')}><svelte:boundary>{#snippet failed(error)}failed25 {str(error)}{/snippet}<u><C5 /></u></svelte:boundary>{#snippet failed(error)}failed24 {str(error)}{/snippet}</svelte:boundary></svelte:boundary>
