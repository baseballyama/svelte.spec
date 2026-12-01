<script>
	let on = $state(true);
</script>

<svelte:body class:dark={on} style:color="red" />
<svelte:document class:dark={on} />
<p>x</p>
