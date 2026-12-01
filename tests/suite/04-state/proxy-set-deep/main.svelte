<script>
	const o = $state({ child: null });
</script>

<button onclick={() => (o.child = { count: 0 })}>set</button>
<button onclick={() => o.child.count++}>inc</button>
<p>{o.child?.count}</p>
