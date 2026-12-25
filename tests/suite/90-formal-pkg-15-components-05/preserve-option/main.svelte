<script>
	import Has from './Has.svelte';
</script><output><Has n="white space"> </Has><Has n="references">&#32;</Has><Has n="after a comment"><!-- c --> </Has><Has n="beside a snippet block">{#snippet row()}r{/snippet} </Has><Has n="empty"></Has><Has n="comment"><!-- c --></Has><Has n="snippet block">{#snippet row()}r{/snippet}</Has></output>