<p class="k one">one</p>
<p class="two">two</p>
<div><p class="k three">three</p></div>

<style>
p { color: red; }
:global(p.k) { color: green; }
:global(p) { color: blue; }
div p { color: red; }
:global(div p.k) { color: green; }
</style>
