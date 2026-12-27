<svelte:options runes={false} />
<script>
	import Outer_3 from './Outer_3.svelte';
	let n = '1';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
</script>
<Outer_3><c>{n}</c></Outer_3>
