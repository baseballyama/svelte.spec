<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class:x={yes}>x</p>
<q class="a" class:x={no} class:y={yes}>x</q>
<b class:x={yes} class={(yes ? 'b' : 'c')}>x</b>
<i class:x={yes} class>x</i>
<i class="probe">x</i>

<style>
	p.x { border-top-style: dotted; }
	q.x { border-right-style: dotted; }
	q.y { border-bottom-style: dotted; }
	q.a.y { border-left-style: dotted; }
	b.x { float: left; }
	b.b.x { clear: both; }
	i.x { position: relative; }
	[class~="x"] { table-layout: fixed; }
	q[class="q"] { vertical-align: top; }
	.probe { outline-style: dotted; }
</style>
