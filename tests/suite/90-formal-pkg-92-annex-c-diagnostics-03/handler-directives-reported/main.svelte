<script>
	let x, tag;
	function f() {}
</script>

<div on:click>x</div>
<li on:click>x</li>
<div on:click={f}>x</div>
<li on:click={f}>x</li>
<div on:click|once>x</div>
<li on:click|once>x</li>
<div on:click|preventDefault|capture={f}>x</div>
<li on:click|preventDefault|capture={f}>x</li>
<div on:click="{f}">x</div>
<li on:click="{f}">x</li>
<div on:click on:keydown>x</div>
<li on:click on:keydown>x</li>
<div on:click on:keydown|once={f}>x</div>
<li on:click on:keydown|once={f}>x</li>
<div on:click on:Keydown>x</div>
<li on:click on:Keydown>x</li>
<div on:mouseover>x</div>
<li on:mouseover>x</li>
<div on:mouseover on:focus>x</div>
<div on:mouseout={f} on:blur|once>x</div>
<div on:mouseout on:mouseover>x</div>
<li on:mouseout on:mouseover>x</li>
