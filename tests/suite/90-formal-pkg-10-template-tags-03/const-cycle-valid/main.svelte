<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#if o}{@const a = b}{@const b = y}{a}{/if}
{#if o}{@const a = (b) => b}{@const b = a}{b}{/if}
{#if o}{@const a = o.b}{@const b = { a }}{b}{/if}
{#if o}{@const a = y}{#if a}{@const b = a}{b}{/if}{/if}
