<p class="v0">t</p>
<p class="v1">t</p>
<p class="v2">t</p>
<p class="v3">t</p>
<p class="v4">t</p>
<i class="ref-k">t</i>

<style>
	@keyframes k { from { opacity: 0; } }
	.v0 { animation-name: k; }
	.v1 { animation-name: other, k; }
	.v2 { animation-name: k,k; }
	.v3 { animation-name: kk, k-k, k; }
	.v4 { animation-name: other; }
	.ref-k { animation-name: k; }
</style>
