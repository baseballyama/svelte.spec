<script>
	import { setContext } from 'svelte';
	let { get } = $props();
	setContext('a', 'inner');
</script>

<p>{get()}</p>
