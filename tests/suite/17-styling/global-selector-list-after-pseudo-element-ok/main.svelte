<div><h1 class="foo" x>hello</h1></div>

<style>
	::foo:global(.foo) { color: red; }
	::foo:global([x]) { color: red; }
	::foo:global(:foo) { color: red; }
</style>
