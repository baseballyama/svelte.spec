<script>
	let x = 0;
</script>

<!-- svelte-ignore reactive_declaration_invalid_placement -->
<button on:click={() => {
	$: x = 1;
}}>a</button>
<button on:click={() => {
	$: x = 2;
}}>b</button>
<!-- svelte-ignore reactive-declaration-invalid-placement -->
<div>
	{#if x}
		{(() => {
			$: return x;
		})()}
	{/if}
</div>
<!-- svelte-ignore export_let_unused -->
<p title={(() => {
	$: return "c";
})()}></p>
