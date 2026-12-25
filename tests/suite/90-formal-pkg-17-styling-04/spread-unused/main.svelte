<script>
	const attrs = { id: 'z', class: 'z', title: 'z' };
</script>

<p {...attrs}>x</p>
<q id="a">x</q>

<style>
	q#z { color: red; }
	q.z { color: red; }
	q[title] { color: red; }
	b#z { color: red; }
</style>
