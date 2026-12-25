<ul>
	<li>a</li>
	<li class="x">b</li>
</ul>

<style>
	li:nth-child(-1) { color: red; }
	li:nth-child(-2n) { color: red; }
	li:nth-child(-2n-1) { color: red; }
	li:nth-child(-2n - 1) { color: red; }
	li:nth-child(2N) { color: red; }
	li:nth-child(2N+1) { color: red; }
	li:nth-child(-N+3) { color: red; }
	li:nth-child(-2n-1 of .x) { color: red; }
</style>
