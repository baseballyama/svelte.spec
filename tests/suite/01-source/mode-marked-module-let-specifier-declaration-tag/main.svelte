<script module>
	let name = 1;
</script>

<script>
	export { name };
</script>

{const g = name}
<p>{g}</p>
