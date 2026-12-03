<script>
	let a = $state(false);
</script>
<p class={a && 'y'}>x</p>
<style>
.y { color: red; }
.false { color: red; }
.NaN { color: red; }
.\30 { color: red; }
.z { color: red; }
</style>
