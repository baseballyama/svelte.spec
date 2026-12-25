<script module>
	const s = $state({});
	s.list = [];
	s.list.push(1);
	export { s };
</script>

<button onclick={() => s.list.pop()}>a</button>
