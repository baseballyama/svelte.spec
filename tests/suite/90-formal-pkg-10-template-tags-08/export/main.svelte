<script>
	import C from './C.svelte';
	let r = $state();
	let s = $state();
	let n = $state(1);
</script>

<C id="r" bind:this={r} /><C id="s" bind:this={s} /><p>{@render r?.uses?.(n)}</p><p>{@render s?.uses?.(n)}</p>{#if r}{@render r.plain(n)}{@render r.renamed()}<b>{typeof(r.uses)} {typeof(r.local)} {r.uses === r.uses} {r.uses === r.renamed} {r.uses === s?.uses}</b>{/if}<button onclick={() => { n += 1 }}>x</button>
