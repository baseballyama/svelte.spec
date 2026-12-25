<script>
	let a = 1;
	function f() {
		a;
		// svelte-ignore foo, empty-block
	}
	f;
	// svelte-ignore foo, empty-block
</script>

<div>{a}<!-- svelte-ignore foo, empty-block --></div>
<div><!-- svelte-ignore foo, empty-block --> text <!-- c --></div>
{#if a}x<!-- svelte-ignore foo, empty-block -->{:else}<!-- svelte-ignore foo, empty-block -->y{/if}
<!-- svelte-ignore foo, empty-block -->
end
