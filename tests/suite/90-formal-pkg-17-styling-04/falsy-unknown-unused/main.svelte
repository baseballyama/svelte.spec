<script>
	const no = Date.now() < 0;
</script>

<p title={(no && 'x')}>x</p>
<q class={(no && 'x')}>x</q>

<style>
	[title="true"] { color: red; }
	[title="null"] { color: red; }
	[title="undefined"] { color: red; }
	[title="y"] { color: red; }
	q.true { color: red; }
	q.null { color: red; }
	q.undefined { color: red; }
	q.y { color: red; }
</style>
