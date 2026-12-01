<script>
	let a = $state(false);
</script>
<p class={{ x: a }}>x</p>
<p class={[a && 'y', 'z']}>x</p>
<style>
.x { color: red; }
.y { color: red; }
.z { color: red; }
.false { color: red; }
</style>
