<script>
	let a = $state(0);
	let o = $state({ n: 0 });
</script>

{#snippet s(p = (a) = 1, q = (o.n) = 2, r = (o.n)++)}{p} {q} {r}{/snippet}

<button onclick={() => (a = 5)}>b</button>
<p>{typeof s}</p>
