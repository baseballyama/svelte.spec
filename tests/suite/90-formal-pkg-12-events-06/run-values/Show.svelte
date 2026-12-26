<script>
	let { onclick, onfoo, on, onClick } = $props();
</script>

<div id="a">
	{typeof onclick === 'function' ? 'function' : String(onclick)}
</div>
<div id="b">
	{typeof onfoo === 'function' ? 'function' : String(onfoo)}
</div>
<div id="c">
	{typeof on === 'function' ? 'function' : String(on)}
</div>
<div id="d">
	{typeof onClick === 'function' ? 'function' : String(onClick)}
</div>
