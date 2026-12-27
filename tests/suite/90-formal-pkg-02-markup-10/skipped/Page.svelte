<script>
	let { v, f } = $props();
</script>

<p {...{ $$x: v, $$slots: 'a', 'data-f': f, foo: f, 'data-a': v }}></p>
<svg {...{ $$x: v, 'data-f': f, 'data-a': v }}></svg>
