<script>
	let { a, b: renamed, 'c-d': cd, ...rest } = $props();
</script>

<p>{Object.keys(rest).join(',')} | {'a' in rest} {'b' in rest} {'c-d' in rest} {'e' in rest} | {rest.e} {rest.a}</p>
