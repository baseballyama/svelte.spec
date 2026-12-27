<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<svelte:boundary onerror={handler('h')}><svelte:boundary><p>{fail('c')}</p>{#snippet pending()}<svelte:boundary onerror={handler('h1')}>{#if true}{$effect.tracking() ? say('content a') : fail('a')}{/if}{#snippet failed(v334, v335)}<i>one {name(v334)}{#if true}{record(v334, v335)}{/if}</i>{/snippet}</svelte:boundary>{/snippet}</svelte:boundary><svelte:boundary onerror={handler('h2')}>{#if true}{$effect.tracking() ? say('content b') : fail('b')}{/if}{#snippet failed(v338, v339)}<i>two {name(v338)}{#if true}{record(v338, v339)}{/if}</i>{/snippet}</svelte:boundary>{#snippet failed(v340, v341)}<i>no {name(v340)}{#if true}{record(v340, v341)}{/if}</i>{/snippet}</svelte:boundary>
