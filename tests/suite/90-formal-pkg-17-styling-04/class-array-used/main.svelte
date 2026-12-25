<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class={['a', (yes && 'b'), [(no ? 'c' : 'd e')], { f: yes, 'g h': yes, 3: no }, ('i' || 'j'), ('k' ?? 'l'), (0 && 'm'), (false && 'n'), ('o' && 'q'), (no && { r: yes }), 3]}>x</p>
<i class="probe">x</i>

<style>
	.a { border-top-style: dotted; }
	.b { border-right-style: dotted; }
	.c { border-bottom-style: dotted; }
	.d.e { border-left-style: dotted; }
	.f { float: left; }
	.g { clear: both; }
	.h { position: relative; }
	.\33  { table-layout: fixed; }
	.i { vertical-align: top; }
	.j { z-index: 3; }
	.k { margin-top: 3px; }
	.l { margin-right: 3px; }
	.m { margin-bottom: 3px; }
	.n { margin-left: 3px; }
	.q { padding-top: 3px; }
	.r { padding-right: 3px; }
	.probe { outline-style: dotted; }
</style>
