<script>
	function f() {}
</script>

<div on:click|once={f} on:keydown|preventDefault={f}></div>
<div on:mouseover|self|once={f} on:focus|capture={f}></div>
