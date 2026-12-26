<script>
	let { a, on, xs } = $props();
</script>

start {a}<b>one</b> two {#if on}<i>if</i>{a}{:else}else{/if} three{#each xs as x (x)}<u>{x}</u>{:else}none{/each}{#key a}<s>key</s>{/key}{#snippet row(v)}<q>{v}</q>row{/snippet}<p>x<em>y</em>z{@render row(a)}w</p>{@render row('r')}end
