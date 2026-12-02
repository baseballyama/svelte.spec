<script>
	export let name = 'world';
	$: upper = name.toUpperCase();
</script>

<input bind:value={name} />
<p>Hello {upper}!</p>
