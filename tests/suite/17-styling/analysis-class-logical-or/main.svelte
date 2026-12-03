<script>
	let a = $state(false), b = $state(false);
</script>
<p class={'r' || 's'}>x</p>
<p class={'q' ?? 't'}>x</p>
<p class={(a ? 'u' : 'v') || (b ? 'w' : 'k')}>x</p>
<style>
.r { color: red; }
.s { color: red; }
.q { color: red; }
.t { color: red; }
.u { color: red; }
.v { color: red; }
.w { color: red; }
.k { color: red; }
.z { color: red; }
.false { color: red; }
</style>
