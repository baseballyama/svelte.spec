<script>
	const yes = Date.now() > 0;
	const attrs = { id: 'z', class: 'z', title: 'z' };
</script>

<p {...attrs} id="a" class="a" title>x</p>
<q class="a" lang="en" class:b={yes} {...attrs}>x</q>

<style>
	p#z { color: red; }
	p.z { color: red; }
	p[title="z"] { color: red; }
	q#z { color: red; }
	q.z { color: red; }
	q[title="z"] { color: red; }
	q[class="z"] { color: red; }
</style>
