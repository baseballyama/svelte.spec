<script>
	const yes = Date.now() > 0;
	const word = Date.now() > 0 ? 'w' : '';
</script>

<p title="a{(yes ? 'b' : 'c')}">x</p>
<q title={word}>x</q>
<i class="probe">x</i>

<style>
	p[title="ab"] { border-top-style: dotted; }
	p[title="ac"] { border-right-style: dotted; }
	p[title$="c"] { border-bottom-style: dotted; }
	p[title^="a"] { border-left-style: dotted; }
	q[title] { float: left; }
	q[title="w"] { clear: both; }
	q[title$="z"] { position: relative; }
	.probe { outline-style: dotted; }
</style>
