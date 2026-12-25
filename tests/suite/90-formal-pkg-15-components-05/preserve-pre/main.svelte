<script>
	import Has from './Has.svelte';
	import Slots from './Slots.svelte';
	import Pre from './Pre.svelte';
</script><output><pre><Has n="in pre"> </Has><b>{#if true}<Has n="nested"> </Has>{/if}</b><Has n="empty"></Has><Has n="comment"><!-- c --></Has><Slots> {#snippet children()}block{/snippet}</Slots></pre><Has n="after pre"> </Has><Pre> </Pre></output>