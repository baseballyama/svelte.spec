<script>
	let { onclick, ...rest } = $props();
</script>

<div id="a" onclick='{onclick}'></div>
<div id="b" onping='{() => { console.log("own ping"); }}' {...rest} onfoo='{() => { console.log("own foo"); if (typeof onclick === 'function') onclick(); }}'></div>
