<p title="ab cd-e">x</p>
<q data-l="en-US" data-e="">x</q>
<i class="probe">x</i>

<style>
	[title] { border-top-style: dotted; }
	[TITLE] { border-right-style: dotted; }
	[title="ab cd-e"] { border-bottom-style: dotted; }
	[title~="ab"] { border-left-style: dotted; }
	[title~="cd-e"] { float: left; }
	[title^="ab c"] { clear: both; }
	[title$="-e"] { position: relative; }
	[title*="b c"] { table-layout: fixed; }
	[data-l|="en"] { vertical-align: top; }
	[data-l|="en-US"] { z-index: 3; }
	[data-e=""] { margin-top: 3px; }
	.probe { outline-style: dotted; }
</style>
