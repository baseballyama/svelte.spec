<style>
	:global(.x) { border-top-style: dotted; }
	:global(.x) :global(.y), :global(p > .z) { border-right-style: dotted; }
	:root, :root.dark { border-bottom-style: dotted; }
	:host { border-left-style: dotted; }
	:is(:global(.x), :global(.y)) { float: left; }
	::view-transition-old(root) { clear: both; }
	:global(.v) { :global(.w) { position: relative; } }
</style>
