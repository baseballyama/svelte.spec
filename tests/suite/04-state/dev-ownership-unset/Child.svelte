<script>
	let { test = $bindable({}) } = $props();
</script>

<button onclick={() => (test.x = {})}>{JSON.stringify(test)}</button>
