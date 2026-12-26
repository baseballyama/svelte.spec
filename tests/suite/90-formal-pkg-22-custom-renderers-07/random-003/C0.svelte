<svelte:options customRenderer="./z.js" />
<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { caught } from './record.js';
	let { s, t, b, c, l, e, f } = $props();
</script>
<svelte:boundary onerror={caught}>{#if c}{t}{:else}z7{t}{/if}{t}<C1 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>d9{t}n2</C1>{#snippet failed(error)}failed {error.message}{t}{/snippet}</svelte:boundary>{t}{#if c}e6<C2 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />{:else}{#if c}{s}{s}{:else}{t}{s}c6{/if}{/if}
