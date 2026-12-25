<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
{const n = class { static { v; } }}
{const m = ([v] = [1])}
