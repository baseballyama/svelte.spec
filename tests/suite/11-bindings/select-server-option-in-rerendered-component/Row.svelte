<script>
	import Option from './Option.svelte';
	let value = $state('c');
</script>

<Option bind:value />
