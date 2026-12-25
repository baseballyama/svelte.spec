<script>
	const no = Date.now() < 0;
</script>

<p title={(no && 'x')}>x</p>
<q class={(no && 'x')}>x</q>
<i class="probe">x</i>

<style>
	[title="x"] { border-top-style: dotted; }
	[title="false"] { border-right-style: dotted; }
	[title="0"] { border-bottom-style: dotted; }
	[title="NaN"] { border-left-style: dotted; }
	[title=""] { float: left; }
	[title] { clear: both; }
	q.x { position: relative; }
	q.false { table-layout: fixed; }
	q.\30  { vertical-align: top; }
	q.NaN { z-index: 3; }
	.probe { outline-style: dotted; }
</style>
