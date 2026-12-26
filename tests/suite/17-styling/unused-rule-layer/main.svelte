<p>p</p>

<style>
	i { @layer second { color: red; } }
	@layer first, second;
	@layer first { p { color: rgb(1, 2, 3); } }
	@layer second { p { color: rgb(4, 5, 6); } }
</style>
