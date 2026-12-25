<script>
	const yes = Date.now() > 0;
	const attrs = { id: 'z', class: 'z', title: 'z' };
</script>

<p {...attrs} id="a" class="a" title>x</p>
<q class="a" lang="en" class:b={yes} {...attrs}>x</q>

<style>
	b.z { color: red; }
</style>
