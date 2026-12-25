<p class="a">a</p>
<p class="b">b</p>
<p class="c">c</p>

<style>
	@keyframes fade { from { opacity: 0; } }
	.a { animation-name: fade/* x */; }
	.b { animation-name: /* a; b */ fade; }
	.c { animation-name: fade; }
</style>
