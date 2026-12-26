<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import { caught } from './record.js';
	import { oops } from './record.js';
	let { s, t, b, c, l, e, f, children } = $props();
</script>
{#if c}{t}<C1 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />{#each l as i (i)}{i}{s}{/each}{:else}{#if b}{s}{t}{s}{/if}<C2 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>{s}{t}</C2>{/if}<svelte:boundary onerror={caught}><svelte:boundary>{oops(f, 'f')}{s}{t}{#snippet failed(error)}failed {error.message}{oops(e, 'e')}{s}{s}{/snippet}</svelte:boundary>{#snippet failed(error)}failed {error.message}{s}j5a1{/snippet}</svelte:boundary>{@render children()}<svelte:boundary><svelte:boundary onerror={caught}>{t}g0</svelte:boundary>{#snippet failed(error)}failed {error.message}{s}{t}{t}{/snippet}</svelte:boundary>
