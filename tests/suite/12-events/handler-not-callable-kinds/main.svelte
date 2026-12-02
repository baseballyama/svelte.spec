<script>
	const values = { bool: true, zero: 0, empty: '', object: {}, symbol: Symbol('s') };
</script>

<button id="bool" onclick={values.bool}>a</button>
<button id="zero" onclick={values.zero}>b</button>
<button id="empty" onclick={values.empty}>c</button>
<p id="object" onping={values.object}></p>
<p id="symbol" onping={values.symbol}></p>
