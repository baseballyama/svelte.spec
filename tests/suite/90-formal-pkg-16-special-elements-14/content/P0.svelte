<script>
	import { called, handler } from './lib.js';
	import P0_1 from './P0_1.svelte';
</script>

<p>before</p><svelte:boundary><b>one</b>{'two'}<svelte:boundary onerror={handler('h')}>nested</svelte:boundary></svelte:boundary><div><svelte:boundary><b>in element</b>{#if true}{#snippet s3_0(v4, v5)}<i>no {v4} {called(v5)}</i>{/snippet}<svelte:boundary failed={s3_0}>in if</svelte:boundary>{:else}no{/if}{#snippet failed(v6, v7)}<i>no {v6} {called(v7)}</i>{/snippet}</svelte:boundary></div><svelte:boundary><P0_1 />{#snippet failed(v8, v9)}<i>no {v8} {called(v9)}</i>{/snippet}</svelte:boundary><svelte:boundary failed={null}>last</svelte:boundary>
