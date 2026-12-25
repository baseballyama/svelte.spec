<script>
	let x, tag;
	function f() {}
</script>

<div on:Click={f}>x</div>
<li on:Click={f}>x</li>
<div on:clickcapture={f}>x</div>
<li on:clickcapture={f}>x</li>
<li on:mouseover on:focus>x</li>
<li on:mouseout={f} on:blur|once>x</li>
<div on:click-={f}>x</div>
<li on:click-={f}>x</li>
<div on:custom>x</div>
<li on:custom>x</li>
