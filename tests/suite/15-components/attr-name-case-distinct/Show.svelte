<script>
	let props = $props();
</script>

<p>{#each Object.keys(props) as key}[{key}={props[key]}]{/each}</p>
