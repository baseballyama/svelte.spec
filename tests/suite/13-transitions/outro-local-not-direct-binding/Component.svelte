<script>
	export let condition;
	let bool = true;

	function foo(node) {
		console.log('called');
		return { duration: 100 };
	}
</script>

<button on:click={() => (condition = false)}>hide</button>
<button on:click={() => (bool = !bool)}>bool</button>

{#if bool}
	<div out:foo></div>
{/if}
