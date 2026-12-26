<p></p>

<style>
	:host { border-top-style: dotted; z-index: 1; }
	:host p { border-right-style: dotted; z-index: 2; }
	::view-transition { border-bottom-style: dotted; z-index: 3; }
	::view-transition-old(root) { border-left-style: dotted; z-index: 4; }
	p { float: left; z-index: 5; }
</style>
