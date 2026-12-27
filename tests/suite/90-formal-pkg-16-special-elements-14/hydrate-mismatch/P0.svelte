<script>
	import { handler, name, record } from './lib.js';
</script>

<svelte:boundary onerror={handler('h')}><div><svelte:boundary onerror={handler('h')}><svelte:boundary onerror={handler('h')}><p>inner</p></svelte:boundary>{#snippet failed(v344, v345)}<i>no {name(v344)}{#if true}{record(v344, v345)}{/if}</i>{/snippet}</svelte:boundary></div>{#snippet failed(v346, v347)}<i>no {name(v346)}{#if true}{record(v346, v347)}{/if}</i>{/snippet}</svelte:boundary><p>last</p>
