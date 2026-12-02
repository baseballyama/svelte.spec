<script>
	export let [first, ...others] = [1, 2, 3];
</script>

<p>{first} {JSON.stringify(others)}</p>
