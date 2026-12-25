<script>
	let x, tag, Child;
	function f() {}
</script>

<div role="button" on:click={f}>x</div>
<div role="button" on:click>x</div>
<div role="button" on:click|once={f}>x</div>
<div role="button" on:focus={f} on:keyup={f}>x</div>
