<script module>
	const v = await Promise.resolve(1);
</script>

<script>
	export let a = 1;
</script>

<p>{a}{v}</p>
