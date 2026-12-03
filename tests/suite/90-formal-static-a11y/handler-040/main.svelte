<script>
	function f() {}
</script>

<div on:click={f}>x</div>
<div on:click|once={f}>x</div>
<div on:click>x</div>
<div on:mouseover={f} on:focus={f}>x</div>
<div on:mouseout={f}>x</div>
<div on:keydown={f} on:click={f}>x</div>
