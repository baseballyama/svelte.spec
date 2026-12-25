<script>
	const yes = Date.now() > 0;
	const word = Date.now() > 0 ? 'w' : '';
</script>

<p class={word}>x</p>
<q class="a {word}">x</q>
<b class={(yes ? 'b' : word)}>x</b>
<i class="a">x</i>

<style>
	p.z { color: red; }
	q.z { color: red; }
	b.z { color: red; }
</style>
