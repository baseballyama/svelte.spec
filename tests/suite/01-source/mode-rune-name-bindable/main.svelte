<script>
	export let a = 1;
	let { b = $bindable() } = $props();
</script>

<p>{a}{b}</p>
