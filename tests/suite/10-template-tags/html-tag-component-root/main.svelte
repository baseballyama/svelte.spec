<script>
	import RawMustache from './RawMustache.svelte';
	let show = $state(false);
	const content = $derived(show ? '<p>First line</p>' : '<p>Another first line</p><p>second</p>');
</script>

<button onclick={() => (show = !show)}>Switch</button>
<RawMustache {content} />
<p>This line should be last.</p>
