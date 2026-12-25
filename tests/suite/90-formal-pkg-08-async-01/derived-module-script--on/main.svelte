<script module>
	const p = Promise.resolve(1);
	export async function f() {
		const x = $derived(await p);
		return () => x;
	}
</script>

<p>x</p>
