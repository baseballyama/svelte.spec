<script>
	import { ok, bad } from './helpers.js';
	import Child from './Child.svelte';

	const p = ok(3);
	const r = bad('rejected');
</script>

<p title={await ok('t')}>a{await p}</p>{#if await ok(true)}{#each await ok([1, 2]) as x}<b>{x}</b>{/each}{/if}<Child v={await ok('prop')}></Child><svelte:boundary>lost{await r}{#snippet failed(e)}<i>{e}</i>{/snippet}</svelte:boundary><svelte:boundary>{await ok('never shown')}{#snippet pending()}pending{/snippet}</svelte:boundary><svelte:head><title>{await ok('title')}</title></svelte:head>
