<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<p>p</p><svelte:boundary><b>{#if true}{say('content')}{/if}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><div>{#snippet s1_0()}<i>attribute</i>{/snippet}<svelte:boundary pending={s1_0}><svelte:boundary><u>{#if true}{say('nested')}{/if}</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary></svelte:boundary></div><svelte:boundary onerror={handler('h')}><b>gone</b>{fail('a')}{#snippet failed(v382, v383)}<i>failed {name(v382)}{#if true}{record(v382, v383)}{/if}</i>{/snippet}{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary>fine{#snippet failed(v384, v385)}<i>no {name(v384)}{#if true}{record(v384, v385)}{/if}</i>{/snippet}{#snippet pending()}wait{/snippet}</svelte:boundary><p>last</p>
