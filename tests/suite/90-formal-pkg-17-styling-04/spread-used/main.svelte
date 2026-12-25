<script>
	const attrs = { id: 'z', class: 'z', title: 'z' };
</script>

<p {...attrs}>x</p>
<q id="a">x</q>
<i class="probe">x</i>

<style>
	p#z { border-top-style: dotted; }
	p.z { border-right-style: dotted; }
	p[title] { border-bottom-style: dotted; }
	p[title="z"] { border-left-style: dotted; }
	p[data-x$="y" s] { float: left; }
	p#y.y { clear: both; }
	.probe { outline-style: dotted; }
</style>
