<svelte:options runes />

<script>
	import { text, fail } from './h.js';
	import C7 from './C7.svelte';
</script>

<svelte:boundary><svelte:boundary>{'gone'}<C7 />{#snippet failed(v0)}{fail(text('again ') + text(v0))}{/snippet}</svelte:boundary>{#snippet failed(v0)}<i>{v0}</i>{/snippet}</svelte:boundary>
