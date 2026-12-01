<div class="foo">x</div>
<style>
:global(div):hover { color: red; }
.foo:global(.bar) { color: red; }
:global(div):global(.a) { color: red; }
</style>
