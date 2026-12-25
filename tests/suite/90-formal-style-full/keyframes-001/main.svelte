<p class="v0">t</p>
<p class="v1">t</p>
<p class="v2">t</p>
<p class="v3">t</p>
<i class="ref-k">t</i>

<style>
	@keyframes k { from { opacity: 0; } }
	.v0 { animation-name: k !important; }
	.v1 { animation-name: other, k !important; }
	.v2 { animation-name: /* x */ k; }
	.v3 { animation-name: k /* x */; }
	.ref-k { animation-name: k; }
</style>
