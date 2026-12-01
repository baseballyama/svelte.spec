<script>
	let a = $state(true);
</script>
<h1>x</h1>{#if a}<h2>y</h2>{/if}<p>z</p>
<style>
h1 + h2 { color: red; }
h1 + p { color: red; }
h1 ~ p { color: red; }
p + h1 { color: red; }
</style>
