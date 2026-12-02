<script>
	import Sub from './Sub.svelte';
	let { attack } = $props();
</script>

<Sub --color={attack} />
