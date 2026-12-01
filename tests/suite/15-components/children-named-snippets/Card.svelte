<script>
	let { header, footer, children, ...rest } = $props();
</script>

<section>
	<h1>{@render header('H')}</h1>
	{@render children?.()}
	<footer>{@render footer()}</footer>
	<p>{Object.keys(rest).join(',')}</p>
</section>
