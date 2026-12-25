<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class:x={yes}>x</p>
<q class="a" class:x={no} class:y={yes}>x</q>
<b class:x={yes} class={(yes ? 'b' : 'c')}>x</b>
<i class:x={yes} class>x</i>

<style>
	p.y { color: red; }
	p.X { color: red; }
	p.xx { color: red; }
	q.b { color: red; }
	b.y { color: red; }
	i.y { color: red; }
	p[class~="y"] { color: red; }
</style>
