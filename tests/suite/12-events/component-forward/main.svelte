<script>
	import Button from './Button.svelte';
	let count = $state(0);
</script>

<Button onclick={() => count++} onping={() => console.log('ping')}>{count}</Button>
