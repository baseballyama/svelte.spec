<span>a</span><em>b</em><div>c</div><b>d</b>

<style>
	:global(.y) i, span { color: red; }
	em { color: red; }
	div, i:global(.y) { color: red; }
	b { color: red; }
</style>
