<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C let:x>{#snippet q()}q{/snippet}{x}</C>
<C><C slot="a" let:x>{#snippet children()}k{/snippet}</C></C>
