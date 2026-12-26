<script>
	let { onclick } = $props();
</script>

<div id="b" onping={() => { console.log("own ping"); }}>
	<div id="c"></div>
</div>
