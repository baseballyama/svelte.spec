<script>
	import C from './C.svelte';
	let value = $state('');
</script>

<C bind:value bind:value />
