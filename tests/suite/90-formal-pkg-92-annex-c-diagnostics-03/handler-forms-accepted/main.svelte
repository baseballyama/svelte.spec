<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<div {@attach f}>x</div>
<div class:click={x}>x</div>
<div style:click={x}>x</div>
<div data-onclick={f}>x</div>
<div click={f}>x</div>
<div use:f>x</div>
