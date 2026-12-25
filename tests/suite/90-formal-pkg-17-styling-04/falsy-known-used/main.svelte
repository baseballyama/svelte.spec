<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p title={('' && 'x')}>x</p>
<q title={(yes ? 'y' : ((yes ? '' : 't') && 'x'))}>x</q>
<b title={('t' && 'x')}>x</b>
<i title={(null && 'x')}>x</i>
<u title={((no && 'x') || 'y')}>x</u>

<style>
	p[title=""] { color: red; }
	p[title="x"] { color: red; }
	q[title=""] { color: red; }
	q[title="x"] { color: red; }
	q[title="y"] { color: red; }
	b[title="x"] { color: red; }
	i[title="x"] { color: red; }
	u[title="0"] { color: red; }
	u[title="y"] { color: red; }
</style>
