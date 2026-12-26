<script>
	export let n = 1;
	const f = async () => await n;
</script>

<button onclick={async () => await f()}>{n}</button>
