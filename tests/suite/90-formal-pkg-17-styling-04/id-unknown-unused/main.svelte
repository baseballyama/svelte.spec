<script>
	const word = Date.now() > 0 ? 'w' : '';
</script>

<p id={word}>x</p>
<q id>x</q>
<b class="z" title="z">x</b>

<style>
	q#z { color: red; }
	b#z { color: red; }
</style>
