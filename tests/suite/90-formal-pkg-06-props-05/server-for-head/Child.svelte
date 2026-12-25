<script>
	let s2 = $state(0);
	let s3 = $state(0);
	let { a, b = $bindable(), c = $bindable() } = $props();

	const results = [
		(() => { for (a of [1, 2, 3]) { const v0 = a; const v1 = s2; s2 = (v1 * 10) + v0; } const v1 = s2; return v1; })(),
		(() => a)(),
		(() => { for (c of [1, 2, 3]) { const v0 = c; const v1 = s3; s3 = (v1 * 10) + v0; } const v1 = s3; return v1; })(),
		(() => c)(),
		(() => { for (b in { x: 0, y: 0 }) {  } const v1 = b; return v1; })(),
		(() => { for (b of []) {  } const v1 = b; return v1; })(),
	];
</script>

<p>{results.map((value) => `${typeof value} ${value}`).join(', ')}</p>
