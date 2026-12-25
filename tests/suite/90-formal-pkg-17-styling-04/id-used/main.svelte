<script>
	const yes = Date.now() > 0;
</script>

<p id="a b">x</p>
<q id={(yes ? 'c' : 'd')}>x</q>
<b id="e{(yes ? '1' : '2')}">x</b>
<i>x</i>
<i class="probe">x</i>

<style>
	#a\ b { border-top-style: dotted; }
	#c { border-right-style: dotted; }
	#d { border-bottom-style: dotted; }
	q#c { border-left-style: dotted; }
	#e1 { float: left; }
	#e2 { clear: both; }
	.probe { outline-style: dotted; }
</style>
