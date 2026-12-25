<script>
	let { u = false } = $props();
</script>

<p class="a{u ? 'b' : ' '}c">a</p>

<style>
	.c { color: red; }
	.a { background-color: red; }
	.abc { top: 0; }
	.ac { top: 0; }
</style>
