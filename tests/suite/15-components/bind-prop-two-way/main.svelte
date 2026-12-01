<script>
	import Input from './Input.svelte';
	let value = $state(1);
</script>

<Input bind:value />
<button onclick={() => (value = 10)}>parent {value}</button>
