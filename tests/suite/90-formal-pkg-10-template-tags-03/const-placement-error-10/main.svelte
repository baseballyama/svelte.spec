<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

<C><slot slot="x">{@const a = 1}{a}</slot></C>
