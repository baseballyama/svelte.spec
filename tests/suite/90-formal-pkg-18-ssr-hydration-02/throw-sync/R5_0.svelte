<svelte:options runes />

<script>
	import { text, fail } from './h.js';
	import C6 from './C6.svelte';
</script>

<svelte:boundary>{'gone'}<C6 />{#snippet failed(v0)}{fail(text('again ') + text(v0))}{/snippet}</svelte:boundary>
