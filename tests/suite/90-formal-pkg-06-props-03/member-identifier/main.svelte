<script>
	let p = $props();
	export function f() {
		return () => (p.$$x = 1);
	}
</script>
