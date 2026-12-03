<script>
	let a = $state(''), b = $state('');
</script>
<p class={a || 'y'}>x</p>
<p class={(a ? 'u' : 'v') ?? b}>x</p>
<style>
.anything { color: red; }
</style>
