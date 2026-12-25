<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

<C><svelte:element this={'p'} slot="x">{@const a = b}{@const b = a}{a}</svelte:element></C>
