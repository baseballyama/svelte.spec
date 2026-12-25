<script>
	import { getContext } from 'svelte';

	let { name } = $props();
	console.log(name + ' ' + getContext('k'));
</script>
