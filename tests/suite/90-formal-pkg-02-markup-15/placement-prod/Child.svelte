<script>
	import Inner from './Inner.svelte';
	let { a } = $props();
</script>

<p><Inner a={a}></Inner></p>
