<script>
	let { p, q = $bindable(1), ...r } = $props();
	let d = $derived(p);
	let e = $derived.by(() => p);
	let s = $state(0);
	function f() {
		s += 1;
	}
	export { p, q, r, d, e, s, f };
</script>

{q}
