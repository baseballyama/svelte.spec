<script>
	import { fail, handler, name, record, say } from './lib.js';
</script>

<p>p</p><svelte:boundary><b>{#if true}{say('content')}{/if}</b>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><div>{#snippet s1_0()}<i>attribute</i>{/snippet}<svelte:boundary pending={s1_0}><svelte:boundary><u>{#if true}{say('nested')}{/if}</u>{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary></svelte:boundary></div><svelte:boundary onerror={handler('h')}><b>gone</b>{fail('a')}{#snippet failed(v392, v393)}<i>failed {name(v392)}{#if true}{record(v392, v393)}{/if}</i>{/snippet}{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary><svelte:boundary>fine{#snippet failed(v394, v395)}<i>no {name(v394)}{#if true}{record(v394, v395)}{/if}</i>{/snippet}{#snippet pending()}wait{/snippet}</svelte:boundary><p>last</p>
