<script>
	const yes = Date.now() > 0;
	const word = Date.now() > 0 ? 'w' : '';
</script>

<p title="a{(yes ? 'b' : 'c')}">x</p>
<q title={word}>x</q>

<style>
	p[title="a"] { color: red; }
	p[title="abc"] { color: red; }
	p[title$="a"] { color: red; }
</style>
