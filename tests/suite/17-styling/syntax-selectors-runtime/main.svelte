<div class="foo">foo</div>
<div class="bar">bar</div>
<div class="-foo">dash</div>
<div class="--foo">double dash</div>
<div title="[">bracket</div>
<x foo={'{;}'}>braces</x>
<p>padding</p>
<span class="k">font</span>

<style>
	.foo,  /* some comment */
	.bar /* some other comment */
	{
		color: red;
	}
	.-foo { color: blue; }
	.--foo { color: green; }
	[title='['] { color: blue; }
	[foo='{;}'] {
		content: "{};[]";
		/* [] ; { } */
		color: red;
	}
	p { padding: 0 /* it's a comment */ 1em; }
	.k { font-family: 'メイ"リオ'; font-weight: bold; }
</style>
