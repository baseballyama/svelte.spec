<script>
	let state = $state({ value: counter });
</script>

{#snippet counter()}<p>Test</p>{/snippet}

{@render state.value()}
<button onclick={() => (state.value = undefined)}>change</button>
