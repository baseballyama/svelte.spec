<script>
	let { 1: one, ...rest } = $props();
</script>

<p>{one}|{JSON.stringify(Object.keys(rest))}|{String(rest[1])}|{1 in rest}</p>
