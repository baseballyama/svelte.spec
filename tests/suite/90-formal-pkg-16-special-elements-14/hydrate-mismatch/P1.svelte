<script>
	import { handler, name, record } from './lib.js';
</script>

<svelte:boundary onerror={handler('h')}><div><svelte:boundary onerror={handler('h')}><svelte:boundary onerror={handler('h')}><p>inner</p></svelte:boundary>{#snippet failed(v350, v351)}<i>no {name(v350)}{#if true}{record(v350, v351)}{/if}</i>{/snippet}</svelte:boundary></div>{#snippet failed(v352, v353)}<i>no {name(v352)}{#if true}{record(v352, v353)}{/if}</i>{/snippet}</svelte:boundary><p>last</p>
