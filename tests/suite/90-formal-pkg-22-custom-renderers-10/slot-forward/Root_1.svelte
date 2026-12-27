<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import Outer_1 from './Outer_1.svelte';
	let n = '1';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
</script>
<Outer_1><c>{n}</c></Outer_1>
