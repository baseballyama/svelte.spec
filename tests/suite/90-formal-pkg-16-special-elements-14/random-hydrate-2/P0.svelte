<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<svelte:boundary><b>t0</b>{#snippet failed(v848, v849)}<i>root {name(v848)}{#if true}{record(v848, v849)}{/if}</i>{/snippet}</svelte:boundary><svelte:boundary onerror={handler('h1')}><b>{#if true}{say('l2')}{/if}</b><b>{#if true}{say('l3')}{/if}</b>{#if true}{$effect.tracking() ? say('content e1') : fail('e1')}{/if}{#snippet failed(v850, v851)}<i>f1 {name(v850)}{#if true}{record(v850, v851)}{/if}</i><b>t4</b>{/snippet}</svelte:boundary>
