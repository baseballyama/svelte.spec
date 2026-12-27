<script>
	import { called, fail, handler, say } from './lib.js';
</script>

<svelte:boundary><b>gone</b><svelte:boundary>gone<svelte:boundary>gone<svelte:boundary onerror={handler('h')}><u>gone</u>{#if fail('e0')}no{/if}{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v80, v81)}<i>around0 {v80} {called(v81)}</i>{/snippet}</svelte:boundary><svelte:boundary>gone<svelte:boundary onerror={handler('h')}>gone<svelte:boundary onerror={handler('h')}><u>gone</u>{#if fail('e1')}no{/if}{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v86, v87)}<i>around1 {v86} {called(v87)}</i>{/snippet}</svelte:boundary><svelte:boundary>kept</svelte:boundary>{#snippet failed(v90, v91)}<i>outer {v90} {called(v91)}</i>{/snippet}</svelte:boundary>
