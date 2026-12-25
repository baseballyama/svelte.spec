<script>
	const yes = Date.now() > 0;
	const no = Date.now() < 0;
</script>

<p class={{ a: yes, 'b c': yes, d: no }}>x</p>

<style>
	.bc { color: red; }
	.false { color: red; }
	.yes { color: red; }
	.z { color: red; }
</style>
