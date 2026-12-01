<script>
	import Parent from './Parent.svelte';

	let value = $state({ count: 0 });
</script>

<Parent bind:value />
