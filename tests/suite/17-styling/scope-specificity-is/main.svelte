<p class="a k one">one</p>
<p class="k two">two</p>
<p class="three">three</p>

<style>
p:is(.a) { color: red; }
:global(p.a.k) { color: green; }
:is(p) { color: red; }
:global(p.k) { color: green; }
:global(p) { color: blue; }
</style>
