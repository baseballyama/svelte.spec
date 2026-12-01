<script>
	let a = $state(5);
	let b = $state();
	let c = $state.raw('raw');
	let d = $state.raw();
</script>

<p>{a} {typeof b} {c} {typeof d}</p>
