<script>
	import { called, fail, handler, say } from './lib.js';
</script>

<svelte:boundary><b>gone</b><svelte:boundary>gone<svelte:boundary>gone<svelte:boundary onerror={handler('h')}><u>gone</u><b>no{say('reached', () => fail('e0'))}</b>{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v96, v97)}<i>around0 {v96} {called(v97)}</i>{/snippet}</svelte:boundary><svelte:boundary>gone<svelte:boundary onerror={handler('h')}>gone<svelte:boundary onerror={handler('h')}><u>gone</u><b>no{say('reached', () => fail('e1'))}</b>{say('not evaluated')}</svelte:boundary></svelte:boundary>gone{#snippet failed(v102, v103)}<i>around1 {v102} {called(v103)}</i>{/snippet}</svelte:boundary><svelte:boundary>kept</svelte:boundary>{#snippet failed(v106, v107)}<i>outer {v106} {called(v107)}</i>{/snippet}</svelte:boundary>
