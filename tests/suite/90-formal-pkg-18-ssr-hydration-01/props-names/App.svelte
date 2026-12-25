<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { a: x = 1, b = x + '?', c: y, ...rest } = $props();
</script>

<p>{x}|{b}|{y}|{rest.z}|{rest.a}</p><i>{runs}</i>
