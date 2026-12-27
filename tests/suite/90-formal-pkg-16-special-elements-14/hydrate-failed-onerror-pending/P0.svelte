<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<svelte:boundary><p>{#if true}{say('content')}{/if}</p>{#snippet pending()}<svelte:boundary onerror={handler('h1')}>{#if true}{$effect.tracking() ? say('content a') : fail('a')}{/if}{#snippet failed(v330, v331)}<i>one {name(v330)}{#if true}{record(v330, v331)}{/if}</i>{/snippet}</svelte:boundary>{/snippet}</svelte:boundary>
