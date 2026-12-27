<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Outer_4 from './Outer_4.svelte';
	let n = '1';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
</script>
<Outer_4><c>{n}</c></Outer_4>
