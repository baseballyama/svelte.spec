<script>
	import { fail, handler, name, record } from './lib.js';
</script>

<svelte:boundary onerror={handler('no')}><div><svelte:boundary><p>x</p></svelte:boundary></div><svelte:boundary onerror={handler('h')}>{$effect.tracking() ? fail('new') : 'server'}{#snippet failed(v364, v365)}<i>yes {name(v364)}{#if true}{record(v364, v365)}{/if}</i>{/snippet}</svelte:boundary>{#snippet failed(v366, v367)}<i>no {name(v366)}{#if true}{record(v366, v367)}{/if}</i>{/snippet}</svelte:boundary>
