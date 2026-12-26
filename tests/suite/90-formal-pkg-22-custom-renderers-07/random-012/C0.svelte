<svelte:options customRenderer="./a.js" />
<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	let { s, t, b, c, l, e, f } = $props();
</script>
{#if c}{#each l as i (i)}{i}{s}x7{/each}<C1 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />w0{/if}<C2 s={s} t={t} b={b} c={c} l={l} e={e} f={f}>p5{s}b5</C2>{#if b}{#if b}{s}y3{t}{:else}{s}{/if}<C4 s={s} t={t} b={b} c={c} l={l} e={e} f={f} /><C5 s={s} t={t} b={b} c={c} l={l} e={e} f={f} />{/if}
