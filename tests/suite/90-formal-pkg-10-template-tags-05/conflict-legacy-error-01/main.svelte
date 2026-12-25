<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C><div slot="x">y</div>{#snippet children()}k{/snippet}</C>
