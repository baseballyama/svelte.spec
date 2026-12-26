<script>
	import C from './C.svelte';
	let n = $state(0);
	let old = $state(null);
	let inner = $state(null);
</script>

{#snippet a()}{n}{/snippet}{#snippet b(f)}<s>{typeof(f)} {f === a} {f === b}</s>{/snippet}
<p>{typeof(a)} {typeof(b)} {typeof(old)} {typeof(n)} {a === a} {a === b} {old === a} {n}</p>{@render b(a)}{@render b(b)}{@render b(1)}
{#each [a, b] as f, i}{#snippet c()}{i}{/snippet}<b>{typeof(f)} {f === a} {typeof(c)} {inner === c} {c === c}</b><button onclick={() => { inner = c }}>inner</button>{/each}<C f={a} g={a}>t{#snippet d()}{/snippet}</C><button onclick={() => { old = a; n += 1 }}>old</button>
