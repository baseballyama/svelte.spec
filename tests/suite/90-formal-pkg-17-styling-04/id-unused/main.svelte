<script>
	const yes = Date.now() > 0;
</script>

<p id="a b">x</p>
<q id={(yes ? 'c' : 'd')}>x</q>
<b id="e{(yes ? '1' : '2')}">x</b>
<i>x</i>

<style>
	#a { color: red; }
	#b { color: red; }
	#A\ b { color: red; }
	#cd { color: red; }
	p#c { color: red; }
	#e { color: red; }
	#\31  { color: red; }
	i#c { color: red; }
</style>
