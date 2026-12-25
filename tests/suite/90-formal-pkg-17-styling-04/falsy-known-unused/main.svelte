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
	p[title="false"] { color: red; }
	q[title="t"] { color: red; }
	q[title="0"] { color: red; }
	b[title="t"] { color: red; }
	b[title=""] { color: red; }
	i[title="null"] { color: red; }
	i[title=""] { color: red; }
</style>
