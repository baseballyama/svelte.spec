<p class="a">a</p>
<p class="b">b</p>
<p class="c">c</p>

<style>
	@keyframes fade { from { opacity: 0; } }
	.a { animation-name: fade!important; }
	.b { animation-name: other, fade!important; }
	.c { animation-name: fade; }
</style>
