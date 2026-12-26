<script>
	let { onclick, onping } = $props();
</script>

<div id="a" onping={onclick}>
	<div id="b" onfoo={onping}></div>
</div>
<div id="c" onclickcapture={onping}>
	<div id="d"></div>
</div>
<div id="e"></div>
