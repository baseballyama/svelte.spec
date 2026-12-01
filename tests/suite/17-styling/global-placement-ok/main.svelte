<div class="foo"><p class="baz">x</p></div>
<style>
.foo :global(.bar) :global(.qux) { color: red; }
.foo :global(.bar):hover { color: red; }
:global(.bar) .baz { color: red; }
</style>
