<script>
	const d = Promise.withResolvers();
	export const resolve = d.resolve;
</script>

<h1>static</h1>
<p>{await d.promise}</p>
<footer>end</footer>
