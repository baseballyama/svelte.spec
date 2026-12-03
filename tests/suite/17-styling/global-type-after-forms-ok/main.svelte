<div><h1 class="bar" id="baz">hello</h1></div>

<style>
	:global(.foo):foo { color: red; }
	:global(.foo)::foo { color: red; }
	:global(.foo)#baz { color: red; }
	:global(.foo)[id] { color: red; }
</style>
