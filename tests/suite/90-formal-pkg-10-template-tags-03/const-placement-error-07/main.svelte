<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

<C><p slot="x"><b>{@const a = 1}{a}</b></p></C>
