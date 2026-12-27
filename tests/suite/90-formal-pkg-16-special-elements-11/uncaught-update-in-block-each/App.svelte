<script>
	import { f, handler, source } from './lib.svelte.js';
</script>

<p>{#if true}{@html f('before', {}, () => source.a)}{/if}</p><svelte:boundary onerror={source.a === '1' ? null : handler('h')}><svelte:boundary><b>{#if true}{@html f('first', {}, () => source.a)}{/if}</b>{#each f('c', { is: '1' }, () => source.a) ? [0] : [] as _}<u>{#if true}{@html f('in-block', { boom: [0, '1', 'in-block!'] }, () => source.a)}{/if}</u>{/each}<u>{#if true}{@html f('after', {}, () => source.a)}{/if}</u></svelte:boundary></svelte:boundary>{#if true}{@html f('last', {}, () => source.a)}{/if}
