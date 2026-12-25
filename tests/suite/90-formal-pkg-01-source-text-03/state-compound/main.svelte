<script module>
	let s = $state(1);
	export { s };
</script>

<script>
	s ??= 2;
</script>

<p>text</p>
