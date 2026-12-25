<p title="ab cd-e">x</p>
<q data-l="en-US" data-e="">x</q>

<style>
	[title="ab"] { color: red; }
	[title~="cd"] { color: red; }
	[title~="b"] { color: red; }
	[title^="b"] { color: red; }
	[title$="d"] { color: red; }
	[title*="bc"] { color: red; }
	[title|="ab"] { color: red; }
	[data-l|="e"] { color: red; }
	[data-l|="en-"] { color: red; }
	[data-e="x"] { color: red; }
	[data-e^="x"] { color: red; }
	[titl] { color: red; }
	q[title] { color: red; }
</style>
