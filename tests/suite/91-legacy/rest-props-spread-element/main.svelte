<script>
	import Input from './Input.svelte';
	let placeholder = 'a';
</script>

<Input label="L" {placeholder} id="i" />
<button on:click={() => (placeholder = 'b')}>x</button>
