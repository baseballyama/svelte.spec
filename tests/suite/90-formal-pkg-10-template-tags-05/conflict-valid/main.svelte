<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C> 
	&#32;&#9;&#13;<!-- c -->{#snippet children()}k{/snippet}{#snippet q()}q{/snippet}</C>
<C>{#snippet q()}q{/snippet}y</C>
<C><C>{#snippet children()}k{/snippet}</C>y</C>
<p>{#snippet children()}k{/snippet}y</p>
