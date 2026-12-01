<script>
	let v = $state('');
</script>
<input bind:value={v} />
<p style:color="red">x</p>
<style>
input[value="a"] { color: red; }
p[style] { color: red; }
</style>
