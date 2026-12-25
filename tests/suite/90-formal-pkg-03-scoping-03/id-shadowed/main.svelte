<script>
	let id = $props.id();
	function f(id) {
		id = 'x';
	}
</script>

{#if true}{let id = $state(1)}<input bind:value={id} />{/if}
