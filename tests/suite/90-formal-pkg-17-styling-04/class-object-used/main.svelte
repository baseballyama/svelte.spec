<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class={{ a: yes, 'b c': yes, d: no }}>x</p>
<i class="probe">x</i>

<style>
	.a { border-top-style: dotted; }
	.b { border-right-style: dotted; }
	.c { border-bottom-style: dotted; }
	.d { border-left-style: dotted; }
	.a.b.d { float: left; }
	.probe { outline-style: dotted; }
</style>
