<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class="a {(yes ? 'b' : 'd e')} f{(no ? '-g' : '')}h i">x</p>
<i class="probe">x</i>

<style>
	.a { border-top-style: dotted; }
	.b { border-right-style: dotted; }
	.d { border-bottom-style: dotted; }
	.e { border-left-style: dotted; }
	.f-gh { float: left; }
	.fh { clear: both; }
	.i { position: relative; }
	.a.b.i { table-layout: fixed; }
	.probe { outline-style: dotted; }
</style>
