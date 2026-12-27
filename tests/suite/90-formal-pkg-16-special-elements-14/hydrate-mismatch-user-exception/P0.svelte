<script>
	import { fail, handler, name, record } from './lib.js';
</script>

<p>p</p><svelte:boundary onerror={handler('no')}><div><svelte:boundary onerror={handler('h1')}><b>gone</b><svelte:boundary><u>{$effect.tracking() ? fail('a') : 'server'}</u>gone</svelte:boundary>{#snippet failed(v370, v371)}<i>one {name(v370)}{#if true}{record(v370, v371)}{/if}</i>{/snippet}</svelte:boundary></div><svelte:boundary onerror={handler('h2')}>{$effect.tracking() ? fail('b') : 'server'}</svelte:boundary>{#snippet failed(v374, v375)}<i>no {name(v374)}{#if true}{record(v374, v375)}{/if}</i>{/snippet}</svelte:boundary><p>last</p>
