<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class={['a', (yes && 'b'), [(no ? 'c' : 'd e')], { f: yes, 'g h': yes, 3: no }, ('i' || 'j'), ('k' ?? 'l'), (0 && 'm'), (false && 'n'), ('o' && 'q'), (no && { r: yes }), 3]}>x</p>

<style>
	.false { color: red; }
	.\30  { color: red; }
	.NaN { color: red; }
	.o { color: red; }
	.gh { color: red; }
	.de { color: red; }
	.true { color: red; }
	.z { color: red; }
</style>
