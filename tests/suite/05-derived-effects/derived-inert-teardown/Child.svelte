<script>
	let { box, api } = $props();
	let d = $derived(box.v * 10);
	api.read = () => d;
	api.destroy = $effect.root(() => {
		return () => console.log('teardown ' + d);
	});
</script>

<p>{d}</p>
