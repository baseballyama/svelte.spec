<script>
	let { value = $bindable() } = $props();
	$effect(() => { console.log([1, value.a.n ?? 'undefined']); });

	export const ops = { 0: () => { [value.a.n] = [5]; }, 1: () => { ({ x: value.a["n"] } = { x: 6 }); } };
	export const now = () => value.a.n;
</script>
