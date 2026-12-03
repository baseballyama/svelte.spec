<script>
	const values = ['x', null, 'x'];
	let i = $state(0);
</script>

<ce-t-set-after-remove foo={values[i]}></ce-t-set-after-remove>
<button onclick={() => i++}>next</button>
