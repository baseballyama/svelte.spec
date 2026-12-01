<div>x</div>
<style>
:global(&) { color: red; }
:global(&.x) div { color: red; }
div { & { color: red; } @media screen { & { color: blue; } } }
</style>
