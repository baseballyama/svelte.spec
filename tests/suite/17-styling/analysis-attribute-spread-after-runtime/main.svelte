<script>
	const props = { id: 'x', title: 'b' };
</script>

<p id="y" title="a" {...props}>a</p>

<style>
	#x { color: red; }
	p[title='b'] { background-color: red; }
</style>
