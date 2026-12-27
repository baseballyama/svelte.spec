<svelte:options runes={false} />
<script>
	import Outer_0 from './Outer_0.svelte';
	let n = '1';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
</script>
<Outer_0><c>{n}</c></Outer_0>
