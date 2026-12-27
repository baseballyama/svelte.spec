<script>
	import { f, handler, source } from './lib.svelte.js';
</script>

<p>{#if true}{f('before', {}, () => source.a)}{/if}</p><svelte:boundary onerror={source.a === '1' ? null : handler('h')}><svelte:boundary><b>{#if true}{f('first', {}, () => source.a)}{/if}</b>{#if f('block', { boom: [0, '1', 'block!'], is: '0' }, () => source.a)}<u>u</u>{/if}<u>{#if true}{f('after', {}, () => source.a)}{/if}</u></svelte:boundary></svelte:boundary>{#if true}{f('last', {}, () => source.a)}{/if}
