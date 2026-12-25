<script module>
	let s = $state(1);
	export { s };
	export const f = (s) => (s = 2);
</script>

<script>
	let s = 1;
	s = 2;
</script>

<p>text</p>
