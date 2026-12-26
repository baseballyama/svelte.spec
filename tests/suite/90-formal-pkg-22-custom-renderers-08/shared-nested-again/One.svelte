<script>
	import Two from './Two.svelte';
	let { i } = $props();
</script>
{i}<Two {i} />
