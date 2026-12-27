<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Outer_2 from './Outer_2.svelte';
	let n = '1';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
</script>
<Outer_2><c>{n}</c></Outer_2>
