<script module>
	let n = 0;
	for await (const x of [1, 2]) n += x;
</script>

<p>{n}</p>
