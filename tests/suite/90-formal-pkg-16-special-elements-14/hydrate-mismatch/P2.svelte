<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<svelte:boundary onerror={handler('h1')}><b>{#if true}{$effect.tracking() ? say('content a') : fail('a')}{/if}</b>{#snippet failed(v354, v355)}<i>one {name(v354)}{#if true}{record(v354, v355)}{/if}</i>{/snippet}</svelte:boundary><svelte:boundary onerror={handler('h')}><div><svelte:boundary onerror={handler('h')}><svelte:boundary onerror={handler('h')}><p>inner</p></svelte:boundary>{#snippet failed(v358, v359)}<i>no {name(v358)}{#if true}{record(v358, v359)}{/if}</i>{/snippet}</svelte:boundary></div>{#snippet failed(v360, v361)}<i>no {name(v360)}{#if true}{record(v360, v361)}{/if}</i>{/snippet}</svelte:boundary><p>last</p>
