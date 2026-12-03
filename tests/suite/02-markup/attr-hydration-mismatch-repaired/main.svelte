<script>
	// the first render (on the server) sees 1, the hydrating client render sees 2
	const n = (globalThis.__attr_hydration_mismatch_repaired = (globalThis.__attr_hydration_mismatch_repaired ?? 0) + 1);
	const server = n === 1;
	const attributes = { 'data-test': server ? '' : undefined };
</script>

<div class={server ? 'foo' : 'bar'} id={server ? 'x' : undefined} title={server ? undefined : 't'}></div>
<a href={server ? '/bar' : '/foo'}>a</a>
<a {...{ href: server ? '/bar' : '/foo' }}>b</a>
<p {...attributes}>p</p>
