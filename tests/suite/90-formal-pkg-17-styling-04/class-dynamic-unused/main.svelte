<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class="a {(yes ? 'b' : 'd e')} f{(no ? '-g' : '')}h i">x</p>

<style>
	.f { color: red; }
	.h { color: red; }
	.ab { color: red; }
	.bf { color: red; }
	.de { color: red; }
	.ef { color: red; }
	.-gh { color: red; }
	.-g { color: red; }
</style>
