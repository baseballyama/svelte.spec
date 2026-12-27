<script>
	import { f, handler, source } from './lib.svelte.js';
</script>

<p>{#if true}{@html f('before', {}, () => source.a)}{/if}</p><svelte:boundary onerror={source.a === '1' ? null : handler('h')}><svelte:boundary><b>{#if true}{@html f('first', {}, () => source.a)}{/if}</b>{#each f('block', { boom: [0, '1', 'block!'], is: '0' }, () => source.a) ? [0] : [] as _}<u>u</u>{/each}<u>{#if true}{@html f('after', {}, () => source.a)}{/if}</u></svelte:boundary></svelte:boundary>{#if true}{@html f('last', {}, () => source.a)}{/if}
